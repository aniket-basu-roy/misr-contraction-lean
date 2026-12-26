module
public import IterateArith
public import IterateStep
@[expose] public section

/-! Accumulate the charged identifiers while descending through the chain
of unsuccessful elections. A birth residue belongs to the unique round
in which the identifier leaves the pending family. -/
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Bands (states)
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic
open Destination (Space)
open Destination.Native.Reseal Destination.Native.Render Election
open scoped Classical
variable {B : Cell} {A : Source B} {k : ℕ} {r : Record A (m k) (s k)} {ι : Type}
open MISR.Cost

theorem count_image {κ : Type} [Fintype ι] [Fintype κ] (L : κ → ι) (p : κ → Prop) :
    tally (fun i => ∃ j, L j = i ∧ p j) ≤ tally p := by
  unfold tally
  apply le_trans _ (Finset.card_image_le (f:=L) (s:=Finset.univ.filter p))
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi
  obtain ⟨j,eq,h⟩ := hi.2
  exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,eq⟩

structure Hop [Fintype ι] (Y : State r ι) (f : Y.Stock) where
  κ : Type
  finite : Fintype κ
  Z : State r κ
  g : Z.Stock
  L : κ → ι
  pair : ∀ j, Z.pair j = Y.pair (L j)
  step : Counts (m k) Y.lists Y.F.ids.length Z.lists Z.F.ids.length
  stats : RoundStats (m k) 1
  active : stats.pending 0 = Fintype.card ι
  finish : stats.pending 1 = @Fintype.card κ finite
  skipped : Fin (m k) → ι → Prop
  charge : (∑ v, tally (skipped v)) ≤ stats.charged 0
  reserve : ι → Option (Fin (m k))
  old : ∀ v : Fin (m k), ∀ e, Kept (Y.L v.val) (f v) e → Kept (Z.L v.val) (g v) e
  fresh : ∀ i, (¬ ∃ j, L j = i) → ∀ v, ¬ skipped v i → reserve i ≠ some v →
    Kept (Z.L v.val) (g v) (Y.pair i)

structure RecordRun [Fintype ι] (Y : State r ι) (f : Y.Stock) (t : ℕ) where
  κ : Type
  Z : State r κ
  g : Z.Stock
  lists : ℕ → ℕ
  pending : ℕ → ℕ
  initial : lists 0 = Y.lists
  atoms : pending 0 = Y.F.ids.length
  steps : ∀ j, j < t → Counts (m k) (lists j) (pending j) (lists (j+1)) (pending (j+1))
  finalCount : lists t = Z.lists
  stats : RoundStats (m k) t
  active : stats.pending 0 = Fintype.card ι
  skipped : Fin (m k) → ι → Prop
  charge : (∑ v, tally (skipped v)) ≤ sumLt stats.charged t + m k * stats.pending t
  reserve : ι → Option (Fin (m k))
  old : ∀ v : Fin (m k), ∀ e, Kept (Y.L v.val) (f v) e → Kept (Z.L v.val) (g v) e
  fresh : ∀ i v, ¬ skipped v i → reserve i ≠ some v →
    Kept (Z.L v.val) (g v) (Y.pair i)

namespace RecordRun
variable [Fintype ι] (Y : State r ι) (f : Y.Stock)

noncomputable def nil : RecordRun Y f 0 where
  κ := ι
  Z := Y
  g := f
  lists _ := Y.lists
  pending _ := Y.F.ids.length
  initial := rfl
  atoms := rfl
  steps _ h := (Nat.not_lt_zero _ h).elim
  finalCount := rfl
  stats := empty (m k) (Fintype.card ι)
  active := rfl
  skipped _ _ := True
  charge := by simp [tally,empty,sumLt]
  reserve _ := none
  old _ _ h := h
  fresh _ _ no := (no trivial).elim

variable {Y f} {t : ℕ}

noncomputable def cons (h : Hop Y f) (b : @RecordRun B A k r h.κ h.finite h.Z h.g t) :
    RecordRun Y f (t+1) :=
  let _ := h.finite
  { κ := b.κ
    Z := b.Z
    g := b.g
    lists := push Y.lists b.lists
    pending := push Y.F.ids.length b.pending
    initial := rfl
    atoms := rfl
    steps i hi := by
      cases i with
      | zero =>
        change Counts (m k) Y.lists Y.F.ids.length (b.lists 0) (b.pending 0)
        rw [b.initial,b.atoms]
        exact h.step
      | succ i => exact b.steps i (Nat.lt_of_succ_lt_succ hi)
    finalCount := b.finalCount
    stats := prepend h.stats b.stats (h.finish.trans b.active.symm)
    active := h.active
    skipped v i := h.skipped v i ∨ ∃ j, h.L j = i ∧ b.skipped v j
    charge := by
      rw [bill]
      have each (v : Fin (m k)) :
          tally (fun i => h.skipped v i ∨ ∃ j, h.L j = i ∧ b.skipped v j) ≤
            tally (h.skipped v) + tally (b.skipped v) :=
        (tally_union _ _).trans (Nat.add_le_add_left (count_image h.L (b.skipped v)) _)
      have cost := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => each v)
      rw [Finset.sum_add_distrib] at cost
      exact cost.trans (Nat.add_le_add h.charge b.charge)
    reserve i := if p : ∃ j, h.L j = i then b.reserve p.choose else h.reserve i
    old v e p := b.old v e (h.old v e p)
    fresh i v skip away := by
      by_cases hit : ∃ j, h.L j = i
      · rw [dif_pos hit] at away
        have good := b.fresh hit.choose v
          (fun q => skip (.inr ⟨_,hit.choose_spec,q⟩)) away
        rw [h.pair,hit.choose_spec] at good
        exact good
      · rw [dif_neg hit] at away
        exact b.old v _ (h.fresh i hit v (fun q => skip (.inl q)) away) }
end RecordRun

end MISR.Integration.Iteration
