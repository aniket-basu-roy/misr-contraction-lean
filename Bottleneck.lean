module
public import Lax610153.FastLift
public import ImprovedScales
@[expose] public section

namespace MISR.Integration
open Lax610153.Versions (base)

theorem parameters (k : Nat) :
    m k = Lax610153.FastLift.m k ∧ s k = Lax610153.FastLift.s k := ⟨rfl,rfl⟩

/-- The old unrestricted cyclic cap cannot be used at the new coefficient. -/
theorem old_cap_too_large {k : Nat} (hk : 0 < k) : c k < (base (s k))^(m k) := by
  have mp : 2^10 ≤ m k := by unfold m; omega
  have bp : 2^60 ≤ base (s k) := by
    calc
      2^60 = ((2^10)^2)^3 := by decide
      _ ≤ (s k)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left mp _) _
      _ ≤ base (s k) := Nat.le_mul_of_pos_left _ (by decide : 0 < 20)
  calc
    c k ≤ (2^(1057*k))^32 := Nat.pow_le_pow_left (Z_le k) _
    _ < (2^60)^(m k) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by unfold m; omega)
    _ ≤ (base (s k))^(m k) := Nat.pow_le_pow_left bp _

theorem trail_cap_fails {k : Nat} (hk : 0 < k) :
    ¬ 48384 * (base (s k))^(m k) ≤ c k :=
  Nat.not_le_of_lt (Nat.lt_of_lt_of_le (old_cap_too_large hk)
    (Nat.le_mul_of_pos_left _ (by decide)))

/-- Every fixed linear exponent eventually fails to dominate the old
unrestricted cap. This is a limitation of the unmodified route only. -/
theorem old_cap_superlinear (a : Nat) {k : Nat} (hk : 2^(a+1) ≤ k) :
    2^(a*k) < (base (s k))^(m k) := by
  have hm : k ≤ m k := by unfold m; omega
  have small : k ≤ base (s k) := by
    apply Nat.le_trans (hm.trans (m_le_s k))
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) (s k)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 20))
  have pos : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk
  calc
    2^(a*k) < 2^((a+1)*k) :=
      Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos)
    _ = (2^(a+1))^k := Nat.pow_mul _ _ _
    _ ≤ (2^(a+1))^(m k) := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hm
    _ ≤ (base (s k))^(m k) := Nat.pow_le_pow_left (hk.trans small) _

end MISR.Integration
