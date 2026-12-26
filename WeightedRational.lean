module
public import WeightedPTAS
@[expose] public section

/-!
A uniform binary PTAS that takes the caller's rational accuracy on the
input tape. Only the table parameter uses a rounded reciprocal. The size
measure includes the full numerator and denominator of the supplied header.
-/
namespace MISR.Integration.Weighted
open Lax610153.BitTree Lax610153.BitStacks Lax610153.Ranking
open Lax610153.Definitions Lax610153.BinaryTime Lax610153.BitDecoder
open Lax263307.WeightedIndependentSet Lax610153Proofs

private theorem rational_of (f : ℕ → ℕ)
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
    (room : ∀ (d k : ℕ), 0 < k →
      d * (f k + k + 4) ≤ 2^((3591347760 + (d+1))*k)) :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℚ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select (f k) a B w
      let limit := (max n 2) ^ (2^(C*k)) * (inputLength ε B w+2)^d
      let start := initial (bits (input ε a B w))
      ∃ (out : List Bool) (t : ℕ),
        Runs p start (initial out) t ∧
        execute limit p start = some (initial out,t) ∧
        t ≤ limit ∧ decodeAnswer n out = some S ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * weight w U ≤ weight w S := by
  obtain ⟨p,d,hd,run⟩ := machine
  refine ⟨p,3591347760+(d+1),d,by omega,hd,?_⟩
  intro ε pos _ k n a B w ok nn S limit start
  have high : 1 / ε ≤ (k:ℚ) := Nat.le_ceil _
  have kp : (0:ℚ) < k := lt_of_lt_of_le (by positivity) high
  have hk : 0 < k := by exact_mod_cast kp
  have head : accuracy ε = k := max_eq_right hk
  have err : 1/(k:ℚ) ≤ ε := by
    rw [div_le_iff₀ kp,mul_comm]
    exact (div_le_iff₀ pos).mp high
  obtain ⟨y,t,rep,exec,time⟩ := run ε a B w pos (rank_proper_of_valid a B ok) nn
  rw [head] at rep exec time
  have bound : t ≤ limit := by
    refine time.trans ((total_padded _ _ _ _ hd).trans ?_)
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by omega)
    exact (Nat.mul_le_mul_left d (Nat.le_trans (Nat.le_add_right _ k)
      (Nat.le_add_right _ 4))).trans (room d k hk)
  have trace := (execute_sound exec).1
  obtain ⟨ind,ratio⟩ := guarantee k hk a B w ok nn
  refine ⟨bits y,t,trace,execute_ok trace bound,bound,decode_answer rep,ind,fun U hU => ?_⟩
  have nonneg : 0 ≤ weight w U := Finset.sum_nonneg (fun i _ => nn i)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left err 1) nonneg).trans (ratio U hU)

theorem rational_ptas :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℚ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
      let S := Lax610153.FastTime.select (width (k+2)) a B w
      let limit := (max n 2) ^ (2^(C*k)) * (inputLength ε B w+2)^d
      let start := initial (bits (input ε a B w))
      ∃ (out : List Bool) (t : ℕ),
        Runs p start (initial out) t ∧
        execute limit p start = some (initial out,t) ∧
        t ≤ limit ∧ decodeAnswer n out = some S ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * weight w U ≤ weight w S :=
  rational_of (fun k => width (k+2)) machine guarantee absorb

end MISR.Integration.Weighted
