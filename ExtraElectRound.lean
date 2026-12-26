module
public import ExtraElectTrim
public import ResFirst
@[expose] public section

/-! Numerical interface between the physical first election and the
round statistics used for the final retained-version argument. -/
namespace MISR.Integration.Election
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Lax610153.Groups Lax610153.TimeRanges
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {M N : ℕ} {J : Type} {mate : Tick → Option Tick} {L : ℕ → Destination.Space N mate}

theorem tally_split (P Q : ι → Prop) :
    tally (fun i => P i ∧ Q i) + tally (fun i => P i ∧ ¬ Q i) = tally P := by
  have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter P) Q
  unfold tally
  convert h using 2 <;> congr 1 <;> ext i <;> simp

theorem tally_union (P Q : ι → Prop) :
    tally (fun i => P i ∨ Q i) ≤ tally P + tally Q := by
  unfold tally
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
  rcases hi with p | q
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,p⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,q⟩)

open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic Destination.Native.Reseal
theorem tally_sub (P : ι → Prop) [Fintype {i // P i}] : Fintype.card {i // P i} = tally P :=
  Fintype.card_subtype P

namespace Sample
variable {F : Family J ℝ M L} (X : Sample F ι) (r : Fin M)
    (d : DecisionData (F.plan completeReal r)) (π : List (F.plan completeReal r).Atom)

def resolve (i : ι) := ¬ X.Cut r i ∧ X.Interior r i

theorem parts :
    tally (X.Cut r) + tally (X.resolve r) + tally (X.accepted r d π) +
      tally (fun i => ¬ X.accepted r d π i) = Fintype.card ι := by
  have one : tally (X.Cut r) + tally (fun i => ¬ X.Cut r i) = Fintype.card ι := by
    unfold tally
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
  have two : tally (X.resolve r) + Fintype.card (X.Outside r) = tally (fun i => ¬ X.Cut r i) := by
    exact (congrArg (tally (X.resolve r) + ·)
      (tally_sub (fun i => ¬ X.Cut r i ∧ ¬ X.Interior r i))).trans
      (tally_split (fun i => ¬ X.Cut r i) (X.Interior r))
  have three : tally (X.accepted r d π) + tally (fun i => ¬ X.accepted r d π i) =
      Fintype.card (X.Outside r) := by
    unfold tally
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
  omega

def skipped (dropAt trim : Fin M → ι → Prop) (v : Fin M) (i : ι) :=
  X.Cut r i ∨ dropAt v i ∨ trim v i

theorem account
    (cheap : M * tally (X.Cut r) ≤ Fintype.card ι)
    (priority : tally (fun i => ¬ X.accepted r d π i) ≤ 2 * tally (X.accepted r d π))
    (dropAt trim : Fin M → ι → Prop)
    (dropped : (∑ v, tally (dropAt v)) ≤ 2*(tally (X.resolve r) + tally (X.accepted r d π)))
    (border : M * (∑ v, tally (trim v)) ≤ tally (X.resolve r)) :
    ∃ R : RoundStats M 1, R.pending 0 = Fintype.card ι ∧
      R.pending 1 = tally (fun i => ¬ X.accepted r d π i) ∧
      R.interior 0 = tally (X.resolve r) ∧ R.selected 0 = tally (X.accepted r d π) ∧
      R.cut 0 = tally (X.Cut r) ∧ R.charged 0 = ∑ v, tally (X.skipped r dropAt trim v) := by
  have each (v : Fin M) : tally (X.skipped r dropAt trim v) ≤
      tally (X.Cut r) + (tally (dropAt v) + tally (trim v)) :=
    (tally_union (X.Cut r) (fun i => dropAt v i ∨ trim v i)).trans
      (Nat.add_le_add_left (tally_union (dropAt v) (trim v)) _)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => each v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at total
  have trimCost := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt r.isLt)).trans border
  refine ⟨⟨fun j => if j = 0 then Fintype.card ι else tally (fun i => ¬ X.accepted r d π i),
    fun _ => tally (X.Cut r),fun _ => tally (X.resolve r),fun _ => tally (X.accepted r d π),
    fun _ => ∑ v, tally (X.skipped r dropAt trim v),?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact X.parts r d π
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact cheap
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact (Nat.add_le_add_left priority (tally (X.accepted r d π))).trans (by omega)
  · intro _ _
    omega

end Sample
end MISR.Integration.Election
