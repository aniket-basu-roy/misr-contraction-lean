module
public import CutRetention
public import CutChart
@[expose] public section

namespace MISR.Integration.Destination.Native
open MISR.Cost

/-- In a round, the next pending count is at most twice the selected
count. Use the smaller omission coefficient of selected pairs. -/
theorem paidFive {M : ℕ} (R : Rounds M) (t : ℕ) :
    sumLt R.charged t + 5 * R.pending t ≤ 5 * R.pending 0 := by
  induction t with
  | zero => simp [sumLt]
  | succ t ih =>
    have part := R.partition t
    have sel := R.selection t
    have cut := R.common t
    have inc := R.charge t
    simp only [sumLt]
    omega

theorem stoppedSix {M : ℕ} (r : RoundStats M (rounds M)) :
    sumLt r.charged (rounds M) + M * r.pending (rounds M) ≤ 6 * r.pending 0 := by
  rw [← r.paid,← r.start]
  have paid := paidFive r.toRounds (rounds M)
  have tail : M * r.toRounds.pending (rounds M) ≤ r.toRounds.pending 0 :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_log2_self (n:=M)))).trans
      (r.toRounds.halving (M.log2+1))
  omega

theorem totalSix {M h n : ℕ} (R : ℕ → RoundStats M (rounds M)) (assigned : ℕ → ℕ)
    (once : sumLt assigned h ≤ n)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i) :
    sumLt (fun i => sumLt (R i).charged (rounds M) + M*(R i).pending (rounds M)) h ≤ 6*n := by
  calc
    _ ≤ sumLt (fun i => 6 * assigned i) h := sumLt_mono fun i hi =>
      (stoppedSix (R i)).trans (Nat.mul_le_mul_left 6 (starts i hi))
    _ = 6 * sumLt assigned h := sumLt_mul _ _ _
    _ ≤ 6*n := Nat.mul_le_mul_left 6 once

namespace Schedule
variable {k h : ℕ} {ι : Type*} [DecidableEq ι] (A : Schedule k ι) (U : Finset ι)
    (K : ℕ → Finset ι) (sub : ∀ v, v < m k → K v ⊆ U)
    (R : ℕ → RoundStats (m k) (rounds (m k))) (assigned : ℕ → ℕ)
    (once : sumLt assigned h ≤ U.card)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (prior : sumLt (fun v => U.card - (K v).card) (m k) ≤
      sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
        m k * (R i).pending (rounds (m k))) h + U.card)

include once starts prior in
theorem fullBudget :
    sumLt (fun v => U.card - ((A.ledger U).after U K v).card) (m k) ≤ 8*U.card := by
  have baseline := totalSix R assigned once starts
  have add := (A.ledger U).deficit U K
  omega

include sub once starts prior in
/-- Precisely the previous +n hypothesis is available before we charge
the cuts. The retained set is characterized by its physical offers. -/
theorem retainedFull (hk : 0 < k) :
    ∃ v : Fin (m k), ∃ B ⊆ K v.val,
      (∀ x, x ∈ B ↔ x ∈ K v.val ∧ ∀ t, ∀ g ∈ A.need x t v.val, g.met) ∧
      128*k * (U.card - B.card) ≤ U.card := by
  let E := A.ledger U
  obtain ⟨v,hv,small⟩ := chooseVersion (fun i => U.card - (E.after U K i).card)
    (show 0 < m k by unfold m; omega) (A.fullBudget U K R assigned once starts prior)
  refine ⟨⟨v,hv⟩,E.after U K v,E.after_sub U K v,
    fun x => A.after_iff U K (sub v hv),?_⟩
  have eq : m k = 8*(128*k) := by unfold m; omega
  conv at small => lhs; lhs; rw [eq]
  rw [Nat.mul_assoc] at small
  exact Nat.le_of_mul_le_mul_left small (by decide)

end Schedule
end MISR.Integration.Destination.Native
