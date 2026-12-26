module
public import WeightedLift
public import WeightedMachine
public import WeightedTime
public import Lax610153Proofs.DecoderSpec
public import Lax610153Proofs.InterpreterSpec
@[expose] public section

/-!
# Weighted MISR in binary time with a linear reciprocal in the exponent of two
The interface and rational-to-real conversion are adapted from Sándor
Kisfaludi-Bak's FastTimeAccuracy and ClosedTheorems (Apache-2.0).
The geometry and the uniform program use the same new width.
-/
open Lax610153.BitTree Lax610153.BitStacks Lax610153.Ranking
open Lax610153.Definitions Lax610153.BinaryTime Lax610153.BitDecoder
open Lax263307.WeightedIndependentSet Lax610153Proofs

namespace MISR.Integration.Weighted

theorem guarantee {n : ℕ} (k : ℕ) (hk : 0 < k) (a : Bool)
    (B : Fin n → Box ℚ) (w : Fin n → ℚ) (ok : ∀ i, validBox a (B i)) (nn : ∀ i, 0 ≤ w i) :
    let S := Lax610153.FastTime.select (width (k+2)) a B w
    Independent a B S ∧ ∀ U : Family n, Independent a B U →
      (1-1/(k:ℚ)) * weight w U ≤ weight w S :=
  capped_rectangle_guarantee_of_valid (width (k+2)) a B w ok nn (1/(k:ℚ)) (by positivity)
    (fun v nonneg => grid k hk (rankBox a B) (rank_proper_of_valid a B ok) v nonneg _
      (ranked_frame a B))

private theorem ptas_of (f : ℕ → ℕ)
    (machine :
    ∃ (p : Code) (d : ℕ), 0 < d ∧
      ∀ {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      0 < ε → (∀ i, proper (rankBox a B i)) → (∀ i, 0 ≤ w i) →
      let W := f (accuracy ε)
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength ε B w)
      ∃ y t, Lax610153.Computing.Rep (Lax610153.FastTime.select W a B w) y ∧
        execute fuel p (initial (bits (input ε a B w))) = some (initial (bits y),t) ∧ t ≤ fuel)
    (guarantee : ∀ {n : ℕ} (k : ℕ) (_hk : 0 < k) (a : Bool)
    (B : Fin n → Box ℚ) (w : Fin n → ℚ) (_ok : ∀ i, validBox a (B i)) (_nn : ∀ i, 0 ≤ w i),
    let S := Lax610153.FastTime.select (f k) a B w
    Independent a B S ∧ ∀ U : Family n, Independent a B U →
      (1-1/(k:ℚ)) * weight w U ≤ weight w S)
    (header_time : ∀ {n k d : ℕ} (B : Fin n → Box ℚ) (v : Fin n → ℚ)
    (_hk : 0 < k) (_hd : 0 < d),
    allowance d n (f k) (inputLength (1/(k:ℚ)) B v) ≤
      (max n 2) ^ (2^((3591347760+(d+1))*k)) *
        (Lax610153.MainTime.instanceLength B v + 2)^d) :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let δ := 1 / (k : ℚ)
      let W := f k
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select W a B w
      let N := Lax610153.MainTime.instanceLength B w
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength δ B w)
      ∃ y t, decodeAnswer n (bits y) = some S ∧ execute fuel p (initial (bits (input δ a B w))) = some (initial (bits y),t) ∧
        t ≤ (max n 2) ^ (2^(C*k)) * (N+2)^d ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S := by
  obtain ⟨p,d,hd,run⟩ := machine
  refine ⟨p,3591347760+(d+1),d,by omega,hd,?_⟩
  intro ε pos small k δ W n a B w ok nn S N fuel
  have hk : 0 < k := (machine_rounding pos small).1
  have head : accuracy δ = k := on_header hk
  have loss : 0 < δ := by unfold δ; positivity
  obtain ⟨y,t,rep,exec,time⟩ := run δ a B w loss (rank_proper_of_valid a B ok) nn
  rw [head] at rep exec time
  obtain ⟨ind,ratio⟩ := guarantee k hk a B w ok nn
  refine ⟨y,t,decode_answer rep,exec,time.trans (header_time B w hk hd),ind,fun U hU => ?_⟩
  have err : (δ : ℝ) ≤ ε := by
    have h := (rounded_accuracy 1 Nat.one_pos ε pos).2
    rw [max_eq_right hk] at h
    simpa only [δ,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using h
  have retained : (1 - (δ:ℝ)) * (weight w U : ℝ) ≤ weight w S := by
    simpa only [δ,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
      using (Rat.cast_le (K:=ℝ)).mpr (ratio U hU)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left err 1)
    (by exact_mod_cast Finset.sum_nonneg (fun i (_ : i ∈ U) => nn i))).trans retained

/-- One compiled program for all accuracies, sizes and contact conventions.
Its output decodes to exactly the family selected by the capped table. -/
theorem ptas :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let δ := 1 / (k : ℚ)
      let W := width (k+2)
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select W a B w
      let N := Lax610153.MainTime.instanceLength B w
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength δ B w)
      ∃ y t, decodeAnswer n (bits y) = some S ∧ execute fuel p (initial (bits (input δ a B w))) = some (initial (bits y),t) ∧
        t ≤ (max n 2) ^ (2^(C*k)) * (N+2)^d ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S :=
  ptas_of (fun k => width (k+2)) machine guarantee header_time

end MISR.Integration.Weighted
