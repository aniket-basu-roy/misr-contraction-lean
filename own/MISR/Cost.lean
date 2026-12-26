module

public import Std

/-!
# Finite accounting for strip contraction and scale changes

All bounds use natural numbers. The charge in a round counts exclusions
summed over the versions. An upper bound on this sum yields an average
bound without representing fractions. The geometric construction must
supply the local inequalities in `Rounds` and `Scales`.
-/

@[expose] public section

namespace MISR.Cost

/-- Sum on the half-open index interval [0,h). -/
def sumLt (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => sumLt a i + a i

theorem sumLt_mono {a b : Nat → Nat} {h : Nat}
    (hstep : ∀ i, i < h → a i ≤ b i) :
    sumLt a h ≤ sumLt b h := by
  induction h with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    exact Nat.add_le_add (ih (fun i hi => hstep i (by omega)))
      (hstep k (by omega))

theorem sumLt_mul (c : Nat) (a : Nat → Nat) (h : Nat) :
    sumLt (fun i => c * a i) h = c * sumLt a h := by
  induction h with
  | zero => simp [sumLt]
  | succ k ih => simp only [sumLt, ih, Nat.mul_add]

/-- Telescoping potential method with no subtractions. -/
theorem amortize (cost potential income : Nat → Nat) (h : Nat)
    (hstep : ∀ i, i < h →
      cost i + potential (i + 1) ≤ potential i + income i) :
    sumLt cost h + potential h ≤ potential 0 + sumLt income h := by
  induction h with
  | zero => simp [sumLt]
  | succ k ih =>
    have hprev := ih (fun i hi => hstep i (by omega))
    have hlast := hstep k (by omega)
    simp only [sumLt]
    omega

/-- At one scale, the actual pending pairs split into common losses,
interior decisions, selected noninterior pairs and the next pending set.
The common cuts have cost at most one m-th of the pending set. At least
one third of the outside pairs resolve. A resolved pair costs at most two
longest-path omissions and, if interior, one additional phase omission.
A finite execution may be extended by zero counts after exhaustion. -/
structure Rounds (m : Nat) where
  pending : Nat → Nat
  cut : Nat → Nat
  interior : Nat → Nat
  selected : Nat → Nat
  charged : Nat → Nat
  partition : ∀ i, cut i + interior i + selected i + pending (i + 1) = pending i
  common : ∀ i, m * cut i ≤ pending i
  selection : ∀ i, pending (i + 1) ≤ 2 * selected i
  charge : ∀ i, charged i ≤ m * cut i + 2 * (interior i + selected i) + interior i

namespace Rounds

variable {m : Nat}

theorem decay (R : Rounds m) (i : Nat) :
    3 * R.pending (i + 1) ≤ 2 * R.pending i := by
  have hp := R.partition i
  have hs := R.selection i
  omega

/-- In particular, 2j rounds reduce the backlog by a factor of at least 2^j. -/
theorem halving (R : Rounds m) (j : Nat) :
    2 ^ j * R.pending (2 * j) ≤ R.pending 0 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have ha := R.decay (2 * k)
    have hb := R.decay (2 * k + 1)
    have ht : 2 * R.pending (2 * (k + 1)) ≤ R.pending (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      omega
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ht) ih

theorem mass (R : Rounds m) (t : Nat) :
    sumLt R.pending t + 3 * R.pending t ≤ 3 * R.pending 0 := by
  induction t with
  | zero => simp [sumLt]
  | succ k ih =>
    have hd := R.decay k
    simp only [sumLt]
    omega

/-- Common cuts plus omissions on resolved pairs consume at most six
units of potential per initial pending pair. -/
theorem paid (R : Rounds m) (t : Nat) :
    sumLt R.charged t + 6 * R.pending t ≤ 6 * R.pending 0 := by
  induction t with
  | zero => simp [sumLt]
  | succ k ih =>
    have hp := R.partition k
    have hc := R.common k
    have hl := R.charge k
    have hd := R.decay k
    simp only [sumLt]
    omega

/-- Stopping early is permitted as soon as the remaining backlog is small. -/
theorem stop (R : Rounds m) (t v : Nat) (hstart : R.pending 0 ≤ v)
    (htail : m * R.pending t ≤ v) :
    sumLt R.charged t + m * R.pending t ≤ 7 * v := by
  have hp := R.paid t
  omega

theorem loss (R : Rounds m) (j v : Nat) (hm : m ≤ 2 ^ j)
    (hstart : R.pending 0 ≤ v) :
    sumLt R.charged (2 * j) + m * R.pending (2 * j) ≤ 7 * v := by
  apply R.stop _ _ hstart
  exact Nat.le_trans (Nat.mul_le_mul_right _ hm) (Nat.le_trans (R.halving j) hstart)

/-- Each actual pair has just one assignment scale. -/
theorem total (R : Nat → Rounds m) (v : Nat → Nat) (j h n : Nat)
    (hm : m ≤ 2 ^ j) (hv : sumLt v h ≤ n)
    (hstart : ∀ i, i < h → (R i).pending 0 ≤ v i) :
    sumLt (fun i => sumLt (R i).charged (2 * j) +
      m * (R i).pending (2 * j)) h ≤ 7 * n := by
  calc
    _ ≤ sumLt (fun i => 7 * v i) h :=
      sumLt_mono (fun i hi => (R i).loss j (v i) hm (hstart i hi))
    _ = 7 * sumLt v h := sumLt_mul 7 v h
    _ ≤ 7 * n := Nat.mul_le_mul_left 7 hv

end Rounds

/-- A single version can be selected for the entire hierarchy. The
threshold b bounds total charge over all m versions. -/
theorem chooseVersion {m b : Nat} (cost : Nat → Nat) (hm : 0 < m)
    (hb : sumLt cost m ≤ b) :
    ∃ i, i < m ∧ m * cost i ≤ b := by
  by_cases h : ∃ i, i < m ∧ m * cost i ≤ b
  · exact h
  · have hpoint : ∀ i, i < m → b + 1 ≤ m * cost i := by
      intro i hi
      have hbad : ¬ m * cost i ≤ b := fun he => h ⟨i, hi, he⟩
      omega
    have hconst : ∀ k, sumLt (fun _ => b + 1) k = k * (b + 1) := by
      intro k
      induction k with
      | zero => simp [sumLt]
      | succ k ih => simp only [sumLt, ih, Nat.succ_mul]
    have hsum : sumLt (fun _ => b + 1) m ≤ sumLt (fun i => m * cost i) m :=
      sumLt_mono hpoint
    rw [hconst, sumLt_mul] at hsum
    have hbad := Nat.le_of_mul_le_mul_left hsum hm
    omega

/-- Indices are shifted so that d i and spine i are the threshold and
cumulative spine count at scale i+1. The initial count is q 0. The unused
last threshold d h may be set to zero. -/
structure Scales (A L n h : Nat) where
  d : Nat → Nat
  q : Nat → Nat
  spine : Nat → Nat
  initial : d 0 ≤ n
  floorBound : ∀ i, i < h → L ≤ d i
  ratio : ∀ i, i < h → L * d (i + 1) ≤ d i
  recurrence : ∀ i, i < h → q (i + 1) ≤ A * (q i + spine i)
  spineBudget : sumLt (fun i => d i * spine i) h ≤ 2 * n

namespace Scales

variable {A L n h : Nat}

/-- Carry precisely the potential needed at the following threshold.
In particular the initial potential involves d 0, the first active
threshold, and incurs no extra factor L. -/
theorem localCharge (S : Scales A L n h) (hL : 2 * A ≤ L)
    (i : Nat) (hi : i < h) :
    S.d i * S.q (i + 1) + 2 * A * S.d (i + 1) * S.q (i + 1) ≤
      2 * A * S.d i * S.q i + 2 * A * (S.d i * S.spine i) := by
  have hr := Nat.le_trans (Nat.mul_le_mul_right (S.d (i + 1)) hL) (S.ratio i hi)
  have hp := Nat.mul_le_mul_right (S.q (i + 1)) hr
  calc
    _ ≤ 2 * (S.d i * S.q (i + 1)) := by omega
    _ ≤ 2 * (S.d i * (A * (S.q i + S.spine i))) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (S.recurrence i hi))
    _ = _ := by simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem weighted (S : Scales A L n h) (hL : 2 * A ≤ L) :
    sumLt (fun i => S.d i * S.q (i + 1)) h ≤ 2 * A * n * (S.q 0 + 2) := by
  have ht := amortize (fun i => S.d i * S.q (i + 1))
    (fun i => 2 * A * S.d i * S.q i)
    (fun i => 2 * A * (S.d i * S.spine i)) h (S.localCharge hL)
  rw [sumLt_mul (2 * A) (fun i => S.d i * S.spine i)] at ht
  have hi := Nat.mul_le_mul_right (S.q 0) (Nat.mul_le_mul_left (2 * A) S.initial)
  have hb := Nat.mul_le_mul_left (2 * A) S.spineBudget
  calc
    _ ≤ 2 * A * n * S.q 0 + 2 * A * (2 * n) := by omega
    _ = _ := by simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem unweighted (S : Scales A L n h) (hL : 2 * A ≤ L) :
    L * sumLt (fun i => S.q (i + 1)) h ≤ 2 * A * n * (S.q 0 + 2) := by
  rw [← sumLt_mul]
  exact Nat.le_trans
    (sumLt_mono (fun i hi => Nat.mul_le_mul_right (S.q (i + 1)) (S.floorBound i hi)))
    (S.weighted hL)

end Scales

/-- Prefix feedback. For L at least two the input bound follows even
when the last term of the marking inequality uses P/(L-1) in place of P.
Here G denotes the enlarged coefficient, independent of L. -/
theorem prefixBound {G L n P : Nat} (hpos : 0 < L) (hG : 2 * G ≤ L * L)
    (hmark : L * L * P ≤ G * (L * n + P)) :
    L * P ≤ 2 * G * n := by
  have hs := Nat.mul_le_mul_right P hG
  rw [Nat.mul_assoc 2 G P] at hs
  rw [Nat.mul_add] at hmark
  have ht : L * L * P ≤ 2 * (G * (L * n)) := by omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using ht

/-- The common price of row endpoints and prefixes is at most n/m.
Here U bounds the weighted total of row counts per input and E,F are
the respective per-unit charges. -/
theorem geometricLoss {m n L E F U G rows P : Nat} (hpos : 0 < L)
    (hprice : m * (E * U + F * (2 * G)) ≤ L)
    (hrows : L * rows ≤ U * n) (hpref : L * P ≤ 2 * G * n) :
    m * (E * rows + F * P) ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    L * (m * (E * rows + F * P)) = m * (E * (L * rows) + F * (L * P)) := by
      simp only [Nat.mul_add, Nat.mul_left_comm]
    _ ≤ m * (E * (U * n) + F * (2 * G * n)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left E hrows) (Nat.mul_le_mul_left F hpref))
    _ = m * (E * U + F * (2 * G)) * n := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    _ ≤ L * n := Nat.mul_le_mul_right n hprice

/-- Combine the average link-loss estimate with the geometric charges.
The same version is used at all scales. -/
theorem totalLoss {m n L E F U G rows P groups : Nat}
    (cost : Nat → Nat) (hm : 0 < m) (hcost : sumLt cost m ≤ 7 * n)
    (hpos : 0 < L) (hprice : m * (E * U + F * (2 * G)) ≤ L)
    (hrows : L * rows ≤ U * n) (hpref : L * P ≤ 2 * G * n)
    (hgroups : m * groups ≤ n) :
    ∃ j, j < m ∧ m * (cost j + (E * rows + F * P) + groups) ≤ 9 * n := by
  obtain ⟨j, hj, hc⟩ := chooseVersion cost hm hcost
  have hg := geometricLoss hpos hprice hrows hpref
  refine ⟨j, hj, ?_⟩
  rw [Nat.mul_add m _ groups, Nat.mul_add m (cost j)]
  omega

/-! ## From a polynomial per round to a single exponential per scale -/

theorem squareBound (j : Nat) : j * j ≤ 2 * 2 ^ j := by
  have hlinear : ∀ i : Nat, i + 1 ≤ 2 ^ i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.pow_succ]
      omega
  induction j with
  | zero => decide
  | succ j ih =>
    have ht := hlinear j
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

/-- At 2j rounds the accumulated overhead remains at most 2^(8am)
when j is the ceiling of the binary logarithm of m. -/
theorem overhead {m j : Nat} (a : Nat) (hlo : m ≤ 2 ^ j) (hhi : 2 ^ j ≤ 2 * m) :
    (m ^ a) ^ (2 * j) ≤ 2 ^ (8 * a * m) := by
  have hs : j * j ≤ 4 * m := by
    have hj := squareBound j
    omega
  calc
    _ ≤ ((2 ^ j) ^ a) ^ (2 * j) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hlo a) _
    _ = 2 ^ ((j * a) * (2 * j)) := by rw [Nat.pow_mul 2 (j * a), Nat.pow_mul 2 j]
    _ = 2 ^ ((2 * a) * (j * j)) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 2 ^ ((2 * a) * (4 * m)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
    _ = 2 ^ (8 * a * m) := by
      rw [show 8 * a * m = (2 * a) * (4 * m) by
        change (2 * 4) * a * m = (2 * a) * (4 * m)
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]

theorem iterateBound (H : Nat → Nat) (t B : Nat)
    (hr : ∀ i, i < t → H (i + 1) ≤ B * H i) :
    H t ≤ B ^ t * H 0 := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hs := ih (fun i hi => hr i (by omega))
    calc
      _ ≤ B * H k := hr k (by omega)
      _ ≤ B * (B ^ k * H 0) := Nat.mul_le_mul_left _ hs
      _ = B ^ (k + 1) * H 0 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc B, Nat.mul_comm B (B ^ k)]

/-- H counts whole lists. Charging their rows once, at the end of the
scale, avoids exponentiating the row bound in the number of rounds. -/
theorem scaleRecurrence {m j a b q beta out : Nat} (H : Nat → Nat)
    (hlo : m ≤ 2 ^ j) (hhi : 2 ^ j ≤ 2 * m)
    (htransfer : H 0 ≤ 2 ^ (b * m) * (q + beta))
    (hr : ∀ i, i < 2 * j → H (i + 1) ≤ m ^ a * H i)
    (hrows : out ≤ 2 ^ m * H (2 * j)) :
    out ≤ 2 ^ ((1 + 8 * a + b) * m) * (q + beta) := by
  have hi := iterateBound H (2 * j) (m ^ a) hr
  have ht := Nat.le_trans hi (Nat.mul_le_mul (overhead a hlo hhi) htransfer)
  calc
    out ≤ 2 ^ m * (2 ^ (8 * a * m) * (2 ^ (b * m) * (q + beta))) :=
      Nat.le_trans hrows (Nat.mul_le_mul_left _ ht)
    _ = _ := by simp only [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_assoc]

/-- A common choice of j works in both the stopping rule and the
whole-list count. -/
theorem dyadic {m : Nat} (hm : 0 < m) :
    ∃ j : Nat, m ≤ 2 ^ j ∧ 2 ^ j ≤ 2 * m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      exact ⟨0, by decide, by decide⟩
    obtain ⟨j, hj, hk⟩ := ih (by omega)
    by_cases hs : m + 1 ≤ 2 ^ j
    · exact ⟨j, hs, by omega⟩
    refine ⟨j + 1, ?_⟩
    rw [Nat.pow_succ]
    omega

/-- The parameter K bounds the previously chosen coefficients. The
threshold ratio L = K^6 pays for both the geometric losses and the
contraction in the scale recurrence. -/
theorem ratioChoice {m A E F G q K : Nat}
    (hK : 2 ≤ K) (hm : m ≤ K) (hA : A ≤ K) (hq : q + 2 ≤ K)
    (hE : E ≤ K) (hF : F ≤ K) (hG : G ≤ K) :
    2 * A ≤ K ^ 6 ∧ 2 * G ≤ K ^ 6 * K ^ 6 ∧
      m * (E * (2 * A * (q + 2)) + F * (2 * G)) ≤ K ^ 6 := by
  have hpos : 0 < K := by omega
  have h2 : 2 * A ≤ K ^ 2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul hK hA
  have hg : 2 * G ≤ K ^ 2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul hK hG
  have h3 : 2 * A * (q + 2) ≤ K ^ 3 := by
    rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ]
    exact Nat.mul_le_mul h2 hq
  have hu : E * (2 * A * (q + 2)) ≤ K ^ 4 := by
    have he := Nat.mul_le_mul hE h3
    rw [Nat.mul_comm K (K ^ 3)] at he
    simpa only [Nat.pow_succ K 3] using he
  have hv : F * (2 * G) ≤ K ^ 4 := by
    have hf := Nat.mul_le_mul hF hg
    rw [Nat.mul_comm K (K ^ 2)] at hf
    have hs : F * (2 * G) ≤ K ^ 3 := by simpa only [Nat.pow_succ K 2] using hf
    exact Nat.le_trans hs (Nat.pow_le_pow_right hpos (by decide))
  refine ⟨Nat.le_trans h2 (Nat.pow_le_pow_right hpos (by decide)), ?_, ?_⟩
  · rw [← Nat.pow_add]
    exact Nat.le_trans hg (Nat.pow_le_pow_right hpos (by decide))
  · have hsum : E * (2 * A * (q + 2)) + F * (2 * G) ≤ 2 * K ^ 4 := by omega
    have hb := Nat.mul_le_mul hm (Nat.le_trans hsum (Nat.mul_le_mul_right (K ^ 4) hK))
    have heq : K * (K * K ^ 4) = K ^ 6 := by
      rw [← Nat.mul_assoc, ← Nat.pow_two, ← Nat.pow_add]
    exact Nat.le_trans hb (Nat.le_of_eq heq)

/-- With K = 2^(cm) this choice has exponent 6cm. -/
theorem ratioPower (c m : Nat) : (2 ^ (c * m) : Nat) ^ 6 = 2 ^ (6 * c * m) := by
  rw [← Nat.pow_mul, Nat.mul_comm (c * m) 6, Nat.mul_assoc 6 c m]

/-- End-to-end integer estimate, conditional on the local counts. The
group charge is bounded before choosing K by using the coefficient
U = 2 A (q₀ + 2). The proof does not require U to dominate E, F or G.
The variables E, F and G bound endpoint, prefix and marking costs, respectively. -/
theorem hierarchyLoss {m n j h K A E F G P groups : Nat}
    (S : Scales A (K ^ 6) n h) (R : Nat → Rounds m)
    (v cost : Nat → Nat) (hm : 0 < m) (ha : 0 < A)
    (hj : m ≤ 2 ^ j) (hstart : ∀ i, i < h → (R i).pending 0 ≤ v i)
    (hv : sumLt v h ≤ n)
    (hcost : sumLt cost m ≤ sumLt (fun i => sumLt (R i).charged (2 * j) +
      m * (R i).pending (2 * j)) h)
    (hgroups : m * (2 * A * (S.q 0 + 2)) * groups ≤
      sumLt (fun i => S.d i * S.q (i + 1)) h)
    (hK : 2 ≤ K) (hmK : m ≤ K) (hA : A ≤ K) (hq : S.q 0 + 2 ≤ K)
    (hE : E ≤ K) (hF : F ≤ K) (hG : G ≤ K)
    (hmark : K ^ 6 * K ^ 6 * P ≤ G * (K ^ 6 * n + P)) :
    ∃ t, t < m ∧ m * (cost t + (E * sumLt (fun i => S.q (i + 1)) h + F * P)
      + groups) ≤ 9 * n := by
  obtain ⟨hL, hfb, hpr⟩ := ratioChoice hK hmK hA hq hE hF hG
  have hpos : 0 < K ^ 6 := Nat.pow_pos (by omega)
  have hp := prefixBound hpos hfb hmark
  have hcharges := Nat.le_trans hcost (Rounds.total R v j h n hj hv hstart)
  have hreorder : 2 * A * n * (S.q 0 + 2) = 2 * A * (S.q 0 + 2) * n := by
    simp only [Nat.mul_assoc, Nat.mul_comm]
  have hu := S.unweighted hL
  rw [hreorder] at hu
  have hw := Nat.le_trans hgroups (S.weighted hL)
  rw [hreorder, Nat.mul_comm m (2 * A * (S.q 0 + 2)), Nat.mul_assoc _ m groups] at hw
  have hU : 0 < 2 * A * (S.q 0 + 2) :=
    Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)
  exact totalLoss cost hm hcharges hpos hpr hu hp (Nat.le_of_mul_le_mul_left hw hU)

/-! ## Repeated marks at later scales

Here absolute scale indices start at the initial frame, and h denotes
the number of terms including that frame. Set the unused d h to zero.
A corner counted in birth i may be marked at every later level.
-/

/-- Weighted count over h scales. -/
def weight (d a : Nat → Nat) (h : Nat) : Nat :=
  sumLt (fun i => d i * a i) h

theorem weight_mono {a b : Nat → Nat} {h : Nat} (d : Nat → Nat)
    (hstep : ∀ i, i < h → a i ≤ b i) :
    weight d a h ≤ weight d b h :=
  sumLt_mono (fun i hi => Nat.mul_le_mul_left (d i) (hstep i hi))

theorem weight_add (d a b : Nat → Nat) (h : Nat) :
    weight d (fun i => a i + b i) h = weight d a h + weight d b h := by
  unfold weight
  induction h with
  | zero => simp [sumLt]
  | succ k ih =>
    simp only [sumLt, ih]
    rw [Nat.mul_add]
    omega

theorem weight_mul (d a : Nat → Nat) (c h : Nat) :
    weight d (fun i => c * a i) h = c * weight d a h := by
  unfold weight
  rw [← sumLt_mul]
  simp only [Nat.mul_left_comm]

/-- Charge a corner to its creation level. Both its later appearances
and the unrecovered terminal potential fit this one initial charge. -/
theorem inheritedBudget (d birth : Nat → Nat) (h : Nat)
    (hr : ∀ i, i < h → 2 * d (i + 1) ≤ d i) :
    weight d (sumLt birth) h ≤ weight d birth h := by
  have ha := amortize (fun i => d i * sumLt birth i)
    (fun i => 2 * d i * sumLt birth i) (fun i => d i * birth i) h
  have hs : ∀ i, i < h → d i * sumLt birth i + 2 * d (i + 1) * sumLt birth (i + 1)
      ≤ 2 * d i * sumLt birth i + d i * birth i := by
    intro i hi
    have ht := Nat.mul_le_mul_right (sumLt birth (i + 1)) (hr i hi)
    have hu : 2 * d (i + 1) * sumLt birth (i + 1)
        ≤ d i * sumLt birth i + d i * birth i := by
      rw [← Nat.mul_add]
      exact ht
    rw [Nat.mul_assoc 2 (d i)]
    omega
  have hh := ha hs
  rw [show sumLt birth 0 = 0 by rfl, Nat.mul_zero, Nat.zero_add] at hh
  unfold weight
  exact Nat.le_trans (Nat.le_add_right _ _) hh

/-- At scale i the chosen prefix count p i is paid for by current
marks (next-level corners and final segment marks) and all earlier
active corners. The coefficient D bounds row mass including the initial
frame in units of L n. The coefficient C bounds current marks in the
same units. No hypothesis here counts the number of entry regions. -/
theorem markingBudget {B C D L n h : Nat} (d q p birth current : Nat → Nat)
    (hr : ∀ i, i < h → 2 * d (i + 1) ≤ d i)
    (hb : ∀ i, i < h → birth i ≤ B * (q i + p i))
    (hm : ∀ i, i < h → L * L * p i ≤ current i + sumLt birth i)
    (hc : weight d current h ≤ C * (L * n))
    (hq : weight d q h ≤ D * (L * n)) :
    L * L * weight d p h ≤ (C + B * D + B) * (L * n + weight d p h) := by
  have hm' : weight d (fun i => L * L * p i) h ≤
      weight d (fun i => current i + sumLt birth i) h := weight_mono d hm
  rw [weight_mul, weight_add] at hm'
  have hb' : weight d birth h ≤ weight d (fun i => B * (q i + p i)) h :=
    weight_mono d hb
  rw [weight_mul, weight_add] at hb'
  have hi := inheritedBudget d birth h hr
  calc
    _ ≤ weight d current h + weight d birth h :=
      Nat.le_trans hm' (Nat.add_le_add (Nat.le_refl _) hi)
    _ ≤ C * (L * n) + B * (D * (L * n) + weight d p h) :=
      Nat.add_le_add hc (Nat.le_trans hb'
        (Nat.mul_le_mul_left B (Nat.add_le_add hq (Nat.le_refl _))))
    _ ≤ _ := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      omega

end MISR.Cost
