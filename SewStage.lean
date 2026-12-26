module
public import SewLayer
public import RenderLists
@[expose] public section

/-! Rebuild all versions. The old physical alphabet is unchanged. The
identity lift transfers Staggered even though the common matching used to
store the rows is now the whole panel pairing. -/
namespace MISR.Integration.Destination.Native.Render.Sewing
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Rings onRing)
open Lax610153.Spines Lax610153.Levels
open MISR.Walk MISR.Walk.Overlay
open MISR.Integration.Global (Safe)
open scoped Classical

variable {B : Cell} {A : Source B} {n p k i : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} {r : Record A (m k) (s k)}
    {a : Sewing L r i} {Y : Space p (lookup r.P)}

namespace Built
variable (b : a.Built Y)

noncomputable def ring (j : Loop Y) := (b.loops j).choose

theorem mem (j : Loop Y) : b.ring j ∈ a.M.rings := (b.loops j).choose_spec.choose

theorem data (j : Loop Y) :
    (Y.rows j.val).d + 1 = (b.ring j).len ∧
    (∀ x, Y.touches j.val x ↔ occupies (b.ring j) (b.ring j).base x) ∧
    Y.cyclicWords j.val = (a.chart (b.ring j) (b.mem j)).full :=
  (b.loops j).choose_spec.choose_spec

noncomputable def layout : Layout Y (m k) i (s k) where
  ring := b.ring
  chart := fun j => a.chart (b.ring j) (b.mem j)
  available := fun j => (b.centers (b.ring j) (b.mem j)).available
  height := fun j => (b.data j).1
  touch := fun j => (b.data j).2.1

include b in
theorem cap (j : Fin p) (cyc : (Y.rows j).cyclic = true)
    (live : ∃ t, (Y.rows j).dom t) : (Y.rows j).d + 1 ≤ 2^(m k) :=
  (b.data ⟨j,live,cyc⟩).1.trans_le (a.cap _ (b.mem ⟨j,live,cyc⟩))

theorem onto (C : Cycle (s k)) (hc : C ∈ a.M.rings) :
    ∃ j, b.ring j = C := by
  obtain ⟨j,cyc,⟨t,h⟩,_,touch,_⟩ := b.centers C hc
  let z : Loop Y := ⟨j,⟨t,h⟩,cyc⟩
  let x := (Y.rows j).entry t 0
  have seen : Y.touches j x := ⟨0,t,Nat.zero_le _,h,rfl⟩
  exact ⟨z,a.rings.apart _ (b.mem z) _ hc x
    ((b.layout.touch z x).mp seen) ((touch x).mp seen)⟩

theorem kept (e : Tick × Tick) :
    (path Y e.1 e.2 ∨ ∃ j, guard (b.layout.ring j) e.1 e.2 ∧
      ((b.layout.chart j).flag e = false ∨ (b.layout.chart j).retain e)) ↔ Safe a.chart e := by
  apply or_congr (b.paths _ _)
  constructor
  · rintro ⟨j,g,h⟩
    exact ⟨b.ring j,b.mem j,g,h⟩
  · rintro ⟨C,hc,g,h⟩
    obtain ⟨j,rfl⟩ := b.onto C hc
    exact ⟨j,g,h⟩

end Built

variable {ι : Type} {S : ι → Segment} {h : Level S B (m k) (s k)}
    {X : ℕ → Space n mate}

theorem localLift {Y : ℕ → Space p (lookup h.book.P)}
    (a : ∀ v : Fin (m k), Sewing (X v.val) h.book v.val)
    (built : ∀ v, (a v).Built (Y v.val)) :
    LocalLift (m k) Reseal.unitChange.send (oldOffers X) (oldOffers Y) :=
  fun j hj w _ offered => ⟨w,Reseal.unitWord w,(built ⟨j,hj⟩).lift _ offered⟩

/-- The amount of physical padding in the index type has no effect on
the total number of stored lists. -/
theorem stage (hk : 0 < k)
    (prev : Staggered (Set Cell) ℝ (m k) (oldOffers X))
    (sound : ∀ v : Fin (m k), Sound (X v.val) h.book)
    (a : ∀ v : Fin (m k), Sewing (X v.val) h.book v.val) :
    ∃ F : Stage h, (∀ v e, F.kept v e ↔ Safe (a v).chart e) ∧
      Plan.Round.total (m k) F.L ≤ ∑ v, (a v).cost ∧
      LocalLift (m k) Reseal.unitChange.send (oldOffers X) (oldOffers F.L) ∧
      (∀ v : Fin (m k), ∀ w, (F.L v.val).offer w → (X v.val).offer w) := by
  let p := ∑ v, (a v).cost
  have bound (v : Fin (m k)) : (a v).cost ≤ p :=
    Finset.single_le_sum (f:=fun u => (a u).cost) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  choose lay ok using fun v => (a v).assemble (sound v) (bound v)
  let pick (j : ℕ) : Fin (m k) := if hj : j < m k then ⟨j,hj⟩ else ⟨0,by unfold m; omega⟩
  let Y := fun j => lay (pick j)
  have built (v : Fin (m k)) : (a v).Built (Y v.val) := by
    have eq : pick v.val = v := by simp only [pick,dif_pos v.isLt]
    rw [show Y v.val = lay v from congrArg lay eq]
    exact ok v
  have lift := localLift (Y:=Y) a built
  let F : Stage h := {
    N := p + p
    mate := lookup h.book.P
    L := Y
    cap := fun v => (built v).cap
    history := .transfer prev Reseal.unitChange.inj lift
    common := fun _ _ edge => (lookup_iff h.book.pairs.matching _ _).mp edge
    own := fun v => (built v).own
    sound := fun v _ _ e => sound v _ _ ((built v).lift _ e)
    display := fun v => (built v).layout }
  refine ⟨F,fun v e => (built v).kept e,?_,lift,fun v => (built v).lift⟩
  have e : (List.finRange (m k)).toFinset = Finset.univ := by ext; simp
  have eq : Plan.Round.total (m k) Y = ∑ v : Fin (m k), Plan.Round.size (Y v.val) := by
    rw [← e,List.sum_toFinset _ (List.nodup_finRange _)]
    rfl
  exact eq.trans_le (Finset.sum_le_sum (fun v _ => (built v).count))

end MISR.Integration.Destination.Native.Render.Sewing
