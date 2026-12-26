module
public import WeightedExponent
public import Lax610153Proofs.MainTheorem
@[expose] public section

/-! The padded bit bound includes the cost of reading the accuracy header.
Adapted from Sándor Kisfaludi-Bak's FastTimeAccuracy (Apache-2.0).
The exponent is linear in the rounded reciprocal before exponentiation. -/
namespace MISR.Integration.Weighted
open Lax610153.BinaryTime Lax610153.Ranking Lax610153Proofs

theorem header_time {n k d : ℕ} (B : Fin n → Box ℚ) (v : Fin n → ℚ)
    (hk : 0 < k) (hd : 0 < d) :
    allowance d n (width (k+2)) (inputLength (1/(k:ℚ)) B v) ≤
      (max n 2) ^ (2^((3591347760+(d+1))*k)) *
        (Lax610153.MainTime.instanceLength B v + 2)^d := by
  refine (total_padded _ _ _ _ hd).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (move_header B v hk) d)).trans ?_)
  rw [mul_pow, ← Nat.mul_assoc, ← pow_mul, ← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.mul_comm (k+4), ← Nat.mul_add, ← Nat.add_assoc]
  exact absorb d k hk

end MISR.Integration.Weighted
