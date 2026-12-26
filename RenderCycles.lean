module
public import RenderTiling
public import ResStore
@[expose] public section

/-! One chart per live cyclic slot suffices for all the Lax ring and
separation conditions. An empty domain contributes no slots. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.Paths Lax610153.Strips Lax610153.ItineraryWindows
open Lax610153.CyclicStrip Lax610153.Predecessor Lax610153Proofs
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {t : ℝ} {i : ℕ} {x y : Tick}

open Lax610153.StripFamily (Rings onRing)
open Lax610153.RowAccounting (slots)

abbrev Loop (L : Space n mate) :=
  {j : Fin n // (∃ t, (L.rows j).dom t) ∧ (L.rows j).cyclic = true}

structure Layout (L : Space n mate) (m i s : ℕ) where
  ring : Loop L → Cycle s
  chart : ∀ j, Reseal.Chart m i (ring j)
  available : ∀ j, (chart j).Available L
  height : ∀ j, (L.rows j.val).d + 1 = (ring j).len
  touch : ∀ j (x : Tick), L.touches j.val x ↔ occupies (ring j) (ring j).base x

def Sound (L : Space n mate) (r : Record A m s) :=
  ∀ x y, L.offer [(x,y)] → r.P x y

theorem coverage (own : Owns L (states r)) (x : Tick) : L.covered x.1 ↔ x ∈ states r := by
  rw [own]
  constructor
  · rintro ⟨a,b,u,h⟩
    refine ⟨(a,b,u),h,?_⟩
    rintro ⟨c,d,v⟩ hit
    obtain ⟨eq,idx,same⟩ := L.row_unique hit h
    exact Prod.ext eq (Prod.ext idx same)
  · rintro ⟨⟨a,b,u⟩,h,_⟩
    exact ⟨a,b,u,h⟩

namespace Layout
variable (D : Layout L m i s)
def layer : Family s := ⟨path L,Set.range D.ring⟩

theorem apart {a b : Loop L} (u : occupies (D.ring a) (D.ring a).base x)
    (v : occupies (D.ring b) (D.ring b).base x) : a = b := by
  obtain ⟨_,_,ha⟩ := (D.touch a x).mpr u
  obtain ⟨_,_,hb⟩ := (D.touch b x).mpr v
  exact Subtype.ext (L.row_unique ha hb).1

theorem rings (own : Owns L (states r)) (sound : Sound L r) : Rings r D.layer.rings := by
  refine ⟨Set.finite_range _,?_,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact (D.chart j).trace.valid
  · rintro _ ⟨j,rfl⟩ a ha u hu
    apply (coverage own _).mp
    exact ⟨_,(D.touch j _).mpr ⟨u,hu,a,ha,rfl⟩⟩
  · rintro _ ⟨j,rfl⟩ x y edge
    exact sound x y (D.available j _ ((D.chart j).full_one edge))
  · rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ x h g
    exact congrArg D.ring (D.apart h g)

theorem off (p : L.pathOnly x.1) : ¬onRing D.layer.rings x := by
  rintro ⟨_,⟨j,rfl⟩,hit⟩
  obtain ⟨a,t,h⟩ := (D.touch _ _).mpr hit
  exact Bool.false_ne_true ((p _ a t h).symm.trans j.property.2)

theorem away (e : D.layer.path x y) : ¬onRing D.layer.rings x :=
  D.off (path_read e).2

theorem domain (own : Owns L (states r)) :
    pathDomain L = {x ∈ states r | ¬onRing D.layer.rings x} := by
  ext x
  refine ⟨fun h => ⟨(coverage own _).mp h.1,D.off h.2⟩,fun h =>
    ⟨(coverage own _).mpr h.1,?_⟩⟩
  intro j a u hit
  cases hc : (L.rows j).cyclic
  · rfl
  · let j' : Loop L := ⟨j,⟨u,hit.2.1⟩,hc⟩
    exact (h.2 ⟨_,⟨j',rfl⟩,(D.touch j' x).mp ⟨a,u,hit⟩⟩).elim

theorem slot_bound : (slots D.layer).ncard ≤ (units L true).ncard := by
  have lift (q : slots D.layer) : ∃ j, D.ring j = q.val.1 := q.property.1
  let j := fun q => (lift q).choose
  have repr (q : slots D.layer) : D.ring (j q) = q.val.1 := (lift q).choose_spec
  let code : slots D.layer → Ticket n := fun q => ⟨(j q).val,q.val.2⟩
  rw [← Nat.card_coe_set_eq,← Set.ncard_univ]
  apply Set.ncard_le_ncard_of_injOn code _ _ (units_finite _ _)
  · intro q _
    have lt := q.property.2
    rw [← repr q,← D.height] at lt
    exact unit_iff.mpr ⟨(j q).property.1,Nat.le_of_lt_succ lt,(j q).property.2⟩
  · intro a _ b _ eq
    have same : j a = j b := Subtype.ext (congrArg Sigma.fst eq)
    exact Subtype.ext (Prod.ext ((repr a).symm.trans ((congrArg D.ring same).trans (repr b)))
      (congrArg (fun p : Ticket n => p.2) eq))

theorem paths (common : Common L r) (own : Owns L (states r)) :
    ∃ U : Destination.Paths, Tiling {x ∈ states r | ¬onRing D.layer.rings x} D.layer.path U ∧
      layerRows D.layer U ≤ rowsAt L ∧ U.ncard ≤ (plainSlots L).ncard := by
  obtain ⟨U,h,g,b⟩ := tiling common
  rw [D.domain own] at h
  exact ⟨U,h,(Nat.add_le_add g D.slot_bound).trans_eq (units_sum L),b⟩

end Layout
end MISR.Integration.Destination.Native.Render
