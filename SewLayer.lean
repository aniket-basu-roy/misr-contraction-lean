module
public import RenderCycles
public import GlobalSafety
public import Lax610153Proofs.RestoreTiling
@[expose] public section

/-! Assemble a path tiling and the retained centers at the common panel
matching. The new layer stores the original full permissions on every
center. Count nonempty lists, irrespective of the number of padding slots. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Rings onRing)
open Lax610153.Strips (Tiling)
open MISR.Walk MISR.Walk.Overlay
open scoped Classical

variable {B : Cell} {A : Source B} {n p k i : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} {r : Record A (m k) (s k)}

structure Sewing (L : Space n mate) (r : Record A (m k) (s k)) (i : ℕ) where
  M : Family (s k)
  W : Destination.Paths
  chart : Reseal.Atlas (m k) i M
  available : Reseal.Installed chart L
  cap : ∀ C ∈ M.rings, C.len ≤ 2^(m k)
  rings : Rings r M.rings
  tiling : Tiling {x ∈ states r | ¬onRing M.rings x} M.path W
  reverse : ∀ x y, M.path x y → M.path y x
  away : ∀ x y, M.path x y → ¬onRing M.rings x
  lift : ∀ w, Switches flip w → (∀ e ∈ w, M.path e.1 e.2) → L.offer w

namespace Sewing
variable (a : Sewing L r i)

noncomputable def cost := a.W.ncard + a.M.rings.ncard

def permissions (C : Cycle (s k)) (w : Word Tick) : Prop :=
  ∃ hc : C ∈ a.M.rings, (a.chart C hc).full w

theorem permissions_eq {C : Cycle (s k)} (hc : C ∈ a.M.rings) :
    a.permissions C = (a.chart C hc).full := by
  funext w
  exact propext ⟨fun ⟨_,ok⟩ => ok, fun h => ⟨hc,h⟩⟩

/-- Both directions of the correspondence are recorded, including for
a center consisting of a single vertex with no incident edges. -/
structure Built (Y : Space p (lookup r.P)) : Prop where
  own : Owns Y (states r)
  paths : ∀ x y, path Y x y ↔ a.M.path x y
  lift : ∀ w, Y.offer w → L.offer w
  count : Plan.Round.size Y ≤ a.cost
  centers : ∀ C hc, Reseal.FullSlot (a.chart C hc) Y
  loops : ∀ j : Loop Y, ∃ C, ∃ hc : C ∈ a.M.rings,
    (Y.rows j.val).d+1 = C.len ∧ (∀ x, Y.touches j.val x ↔ occupies C C.base x) ∧
      Y.cyclicWords j.val = (a.chart C hc).full

theorem ring_lift {Y : Space p (lookup r.P)}
    (h : RingRealization r a.M.rings a.permissions Y)
    (w : Word Tick) (off : Y.offer w) : L.offer w := by
  rcases off with nil | ⟨j,plain,t,ht,_⟩ | ⟨j,_,test,all⟩
  · exact .inl nil
  · exact (Bool.false_ne_true (plain.symm.trans (h.rows _ ⟨t,ht⟩).1)).elim
  cases w with
  | nil => exact .inl rfl
  | cons e l =>
    obtain ⟨_,u,row⟩ := (all e List.mem_cons_self).1
    obtain ⟨_,C,hc,_,_,eq⟩ := h.rows j ⟨u,row.2.1⟩
    rw [eq,a.permissions_eq hc] at test
    rcases test with f|b
    · exact a.available C hc _ f
    · simpa only [back_back] using L.reverse (a.available C hc _ b)

theorem path_sub (sound : Sound L r) (x y : Tick) (e : a.M.path x y) : r.P x y :=
  sound x y (a.lift [(x,y)] True.intro (fun _ h => by rw [List.mem_singleton.mp h]; exact e))

theorem paired_of_sub {P : Lax610153.Walks.System} (rev : ∀ x y, P x y → P y x)
    (sub : ∀ x y, P x y → r.P x y) : Paired P :=
  ⟨rev,⟨fun _ _ _ x y => r.pairs.matching.1 _ _ _ (sub _ _ x) (sub _ _ y),
     fun _ _ _ x y => r.pairs.matching.2 _ _ _ (sub _ _ x) (sub _ _ y)⟩,
    fun _ e => r.pairs.different _ (sub _ _ e)⟩

theorem assemble (sound : Sound L r) (pad : a.cost ≤ p) :
    ∃ Y : Space (p+p) (lookup r.P), a.Built Y := by
  have wp : a.W.ncard ≤ p := (Nat.le_add_right _ _).trans pad
  have cp : a.M.rings.ncard ≤ p := (Nat.le_add_left _ _).trans pad
  obtain ⟨P,hP⟩ := pathLayer (mate:=lookup r.P) a.tiling
    (paired_of_sub a.reverse (a.path_sub sound))
    (fun x y h => ⟨pair_inside r x y (a.path_sub sound x y h), a.away x y h⟩)
    (fun _ h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩)
    (fun x y h => (lookup_iff r.pairs.matching _ _).mpr (a.path_sub sound x y h)) wp
  obtain ⟨R,hR⟩ := ringLayer (mate:=lookup r.P) a.rings
    (fun C hc x y h => (lookup_iff r.pairs.matching _ _).mpr (a.rings.sub C hc x y h))
    cp a.permissions
  have d : Apart P R := by
    intro x e f
    exact ((hP.covered (x,false)).mp e).2 ((hR.covered (x,false)).mp f)
  have cov : ∀ x : Tick, (merge d).covered x.1 ↔ x ∈ states r := by
    intro x
    rw [merge_covered,hP.covered x,hR.covered x]
    constructor
    · rintro (⟨h,_⟩|⟨C,hC,t,ht,j,hj,eq⟩)
      · exact h
      · have h := a.rings.inside C hC j hj t ht
        change x.1.1 ∈ A.U ∧ x.1.2 ∈ Set.Icc (r.R.lo x.1.1) (r.R.hi x.1.1)
        rw [← eq]
        exact h
    · intro hx
      by_cases h : onRing a.M.rings x
      · exact .inr h
      · exact .inl ⟨hx,h⟩
  refine ⟨merge d,uniqueRows _ cov,?_,?_,?_,?_,?_⟩
  · intro x y
    unfold path
    rw [splitExists (n:=p) (p:=p),← hP.edge]
    simp only [merge,Fin.addCases_left,Fin.addCases_right]
    constructor
    · rintro (⟨j,_,u,hu,g⟩|⟨j,plain,u,hu,_⟩)
      · exact ⟨j,u,hu,g⟩
      · exact (Bool.false_ne_true (plain.symm.trans (hR.rows _ ⟨u,hu⟩).1)).elim
    · rintro ⟨j,u,hu,g⟩
      exact .inl ⟨j,hP.plain _,u,hu,g⟩
  · intro w
    rw [merge_offer,hP.offers]
    exact fun h => h.elim (fun g => a.lift _ g.1 g.2) (a.ring_lift hR w)
  · rw [merge_size]
    exact Nat.add_le_add hP.count hR.count
  · intro C hc
    obtain ⟨j,hj,dom,len,touch,eq⟩ := hR.placed C hc
    refine ⟨j.natAdd p,?_⟩
    simp only [Layer.touches,Layer.rowAt,merge,Fin.addCases_right]
    exact ⟨hj,dom,len,touch,eq.trans (a.permissions_eq hc)⟩
  · rintro ⟨j,dom,cyc⟩
    revert dom cyc
    refine Fin.addCases (m:=p) (n:=p) ?_ ?_ j
    · intro b _ hb
      simp only [merge,Fin.addCases_left,hP.plain] at hb
      exact (Bool.false_ne_true hb).elim
    · intro b hb _
      simp only [merge,Fin.addCases_right] at hb
      obtain ⟨_,C,hc,len,touch,eq⟩ := hR.rows b hb
      refine ⟨C,hc,?_⟩
      simp only [Layer.touches,Layer.rowAt,merge,Fin.addCases_right]
      exact ⟨len,touch,eq.trans (a.permissions_eq hc)⟩

open Lax610153.Paths (short)
open Lax610153.BandMaps (domainCost)
open MISR.Integration.Global (Safe)

noncomputable def allowance (r : Record A (m k) (s k)) (M : Family (s k)) (z : ℕ) :=
  (2^(m k)+1)^2 * (24*(z+2*(M.rings.ncard*2^(m k))+2*r.D.ncard)+12*A.U.ncard) +
    M.rings.ncard

/-- The occupied bands include both copies of every central position, even an
isolated vertex. Removing them leaves exactly the complement for the paths. -/
theorem ofCost {M : Family (s k)} {z : ℕ}
    (chart : Reseal.Atlas (m k) i M)
    (available : Reseal.Installed chart L) (cap : ∀ C ∈ M.rings, C.len ≤ 2^(m k))
    (rings : Rings r M.rings) (pair : Paired M.path) (sub : ∀ x y, M.path x y → r.P x y)
    (away : ∀ x y, M.path x y → ¬onRing M.rings x)
    (lift : ∀ w, Switches flip w → (∀ e ∈ w, M.path e.1 e.2) → L.offer w)
    (price : domainCost M.path z) (small : short M.path (2^(m k))) :
    ∃ a : Sewing L r i, (∀ e, Safe a.chart e ↔ Safe chart e) ∧
      a.cost ≤ allowance r M z := by
  obtain ⟨F,finite,count,bands,cover⟩ := ring_bands rings cap
  have eq : ∀ x, x ∈ ⋃₀ F ↔ other x ∈ ⋃₀ F := by
    intro x
    rw [cover]
    rfl
  have avoid : ∀ x y, M.path x y → x ∉ ⋃₀ F := by
    rw [cover]
    exact away
  obtain ⟨W,tile,_,bound⟩ := tile_away r pair sub price finite bands eq avoid small
  have costW := (strip_count tile).trans bound
  rw [cover] at tile
  refine ⟨⟨M,W,chart,available,cap,rings,tile,pair.reverse,away,lift⟩,
    fun _ => Iff.rfl,Nat.add_le_add_right (costW.trans (Nat.mul_le_mul_left _ ?_)) _⟩
  omega

end Sewing
end MISR.Integration.Destination.Native.Render
