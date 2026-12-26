module
public import ImprovedScales
@[expose] public section

/-! Absorb the fixed binary machine cost and the reciprocal accuracy header.
Here k only needs to be positive. The geometric construction is run at k+2. -/

namespace MISR.Integration.Weighted

theorem rectangle_width (k : Nat) (hk : 0 < k) :
    width (k+2) ≤ 2^(3591347760*k) := by
  apply Nat.le_trans (width_le _)
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem header_room (k : Nat) : k+4 ≤ width (k+2) := by
  have h := (Z_large (show 0 < k+2 by omega)).1
  have h' : gap (k+2) ≤ width (k+2) := Nat.le_pow (by decide : 0 < 130)
  exact Nat.le_trans (by omega : k+4 ≤ Z (k+2)) (Nat.le_trans (gap_ge_Z _) h')

theorem absorb (d k : Nat) (hk : 0 < k) :
    d * (width (k+2) + k + 4) ≤ 2^((3591347760 + (d+1))*k) := by
  have small := header_room k
  have aux : width (k+2) + k + 4 ≤ width (k+2) * 2 := by omega
  have top : d+1 ≤ (d+1)*k := Nat.le_mul_of_pos_right _ hk
  calc
    _ ≤ 2^d * (2^(3591347760*k) * 2) :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.le_trans aux (Nat.mul_le_mul_right 2 (rectangle_width k hk)))
    _ = 2^(3591347760*k + (d+1)) := by
      rw [Nat.pow_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2^d), Nat.mul_assoc]
    _ ≤ _ := by
      rw [Nat.add_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left top _)

end MISR.Integration.Weighted
