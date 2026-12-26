module
public import ImprovedContraction
public import MISR.Cost
@[expose] public section

/-!
# One common version for every scale

The only inputs are counts. The geometric history must supply the partition,
cut, selection and charge inequalities in MISR.Cost.Rounds, assignment at
most once, and an upper bound on the *total* number missing across versions.
The latter does not assert the existence of any good version.
-/

namespace MISR.Integration
open MISR.Cost

/-- All common cuts, omissions and discarded tails at the scheduled stop. -/
def chargedAt {k : Nat} (r : Rounds (m k)) : Nat :=
  sumLt r.charged (rounds (m k)) + m k * r.pending (rounds (m k))

theorem stopped_total {k h n : Nat} (R : Nat → Rounds (m k))
    (assigned : Nat → Nat) (once : sumLt assigned h ≤ n)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i) :
    sumLt (fun i => chargedAt (k := k) (R i)) h ≤ 7*n :=
  Rounds.total R assigned ((m k).log2+1) h n (Nat.le_of_lt Nat.lt_log2_self) once starts

/-- One common version loses at most one part in 128k. The allowance of n
in the aggregate accounting is optional. With exact charging, the 7n
estimate already suffices because m = 1024k. -/
theorem retained_version {k h n : Nat} (hk : 0 < k)
    (R : Nat → Rounds (m k)) (assigned kept : Nat → Nat)
    (once : sumLt assigned h ≤ n)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (accounted : sumLt (fun v => n - kept v) (m k) ≤
      sumLt (fun i => chargedAt (k := k) (R i)) h + n) :
    ∃ v : Fin (m k), 128*k * (n - kept v.val) ≤ n := by
  have total := stopped_total (k := k) R assigned once starts
  have bound : sumLt (fun v => n - kept v) (m k) ≤ 8*n := by omega
  obtain ⟨v,hv,small⟩ := chooseVersion (fun v => n - kept v)
    (show 0 < m k by unfold m; omega) bound
  refine ⟨⟨v,hv⟩,?_⟩
  change 128*k*(n-kept v) ≤ n
  have eq : m k = 8*(128*k) := by unfold m; omega
  rw [eq, Nat.mul_assoc] at small
  exact Nat.le_of_mul_le_mul_left small (by decide)

/-- A finite run may stop with a nonzero backlog. No inequalities are
required beyond the cutoff. -/
structure RoundStats (M t : Nat) where
  pending : Nat → Nat
  cut : Nat → Nat
  interior : Nat → Nat
  selected : Nat → Nat
  charged : Nat → Nat
  partition : ∀ i, i < t → cut i + interior i + selected i + pending (i+1) = pending i
  cutMass : ∀ i, i < t → M*cut i ≤ pending i
  priority : ∀ i, i < t → selected i + pending (i+1) ≤ 3*selected i
  omissions : ∀ i, i < t → charged i ≤ M*cut i + 2*(interior i + selected i) + interior i

namespace RoundStats

variable {M t : Nat}

/-- A purely algebraic extension for using Rounds.total. At the cutoff,
the pending count is recorded exactly. In the unused suffix we transfer
the whole backlog to the numerical selection column at zero cost. This
suffix is excluded from the summation; the discarded tail is paid in full. -/
def toRounds (r : RoundStats M t) : Rounds M where
  pending i := if i ≤ t then r.pending i else 0
  cut i := if i < t then r.cut i else 0
  interior i := if i < t then r.interior i else 0
  selected i := if i < t then r.selected i else if i ≤ t then r.pending i else 0
  charged i := if i < t then r.charged i else 0
  partition i := by
    by_cases h : i < t
    · simpa only [↓reduceIte, h, (show i+1 ≤ t by omega),
        (show i ≤ t by omega)] using r.partition i h
    · simp [h, show ¬i+1 ≤ t by omega]
  common i := by
    by_cases h : i < t
    · simp only [↓reduceIte, h, (show i ≤ t by omega)]
      exact r.cutMass i h
    · simp [h]
  selection i := by
    by_cases h : i < t
    · simp only [↓reduceIte, h, (show i+1 ≤ t by omega)]
      have p := r.priority i h
      omega
    · simp [show ¬i+1 ≤ t by omega]
  charge i := by
    by_cases h : i < t
    · simp only [↓reduceIte, h]
      exact r.omissions i h
    · simp [h]

theorem start (r : RoundStats M t) : r.toRounds.pending 0 = r.pending 0 := by
  simp [toRounds]

theorem paid (r : RoundStats M t) :
    sumLt r.toRounds.charged t + M*r.toRounds.pending t =
      sumLt r.charged t + M*r.pending t := by
  have exactC (i : Nat) (hi : i < t) : r.toRounds.charged i = r.charged i := by
    simp [toRounds, hi]
  have equal : sumLt r.toRounds.charged t = sumLt r.charged t :=
    Nat.le_antisymm (sumLt_mono fun i hi => Nat.le_of_eq (exactC i hi))
      (sumLt_mono fun i hi => Nat.le_of_eq (exactC i hi).symm)
  rw [equal]
  simp [toRounds]

end RoundStats

theorem retained_finite {k h n : Nat} (hk : 0 < k)
    (R : Nat → RoundStats (m k) (rounds (m k))) (assigned kept : Nat → Nat)
    (once : sumLt assigned h ≤ n)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (accounted : sumLt (fun v => n - kept v) (m k) ≤
      sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
        m k * (R i).pending (rounds (m k))) h + n) :
    ∃ v : Fin (m k), 128*k * (n - kept v.val) ≤ n := by
  apply retained_version (h := h) hk (fun i => (R i).toRounds) assigned kept once
  · intro i hi
    rw [RoundStats.start]
    exact starts i hi
  · exact Nat.le_trans accounted (Nat.add_le_add_right (sumLt_mono fun i _ =>
      Nat.le_of_eq (R i).paid.symm) n)

end MISR.Integration
