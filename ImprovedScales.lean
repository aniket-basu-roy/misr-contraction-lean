module
public import Std
@[expose] public section

/-!
# Numerical scales for a cap of 2^m

The fixed powers and the choices of m and s match Lax610153.FastLift. The
cap is changed to 2^m. For the gap, a specified power of two replaces the
least power of two. These are arithmetic statements only. Their application
requires an independent proof of the geometric and loss hypotheses with this cap.
-/

namespace MISR.Integration

set_option exponentiation.threshold 9000

def m (k : Nat) : Nat := 16 * (64 * k)
def s (k : Nat) : Nat := (m k)^2
def Z (k : Nat) : Nat := m k * s k * 2^(m k)
def c (k : Nat) : Nat := (Z k)^32
def C (k : Nat) : Nat := (c k)^4
def groupSize (k : Nat) : Nat := (C k)^8
def H (k : Nat) : Nat := (groupSize k * Z k)^8
def gapFor (a k : Nat) : Nat := 2 ^ ((a * 8712) * k)
def gap (k : Nat) : Nat := gapFor 1057 k
def budget (k : Nat) : Nat := (gap k)^17
def width (k : Nat) : Nat := (gap k)^130

theorem m_le_s (k : Nat) : m k ≤ s k :=
  Nat.le_self_pow (by decide : 2 ≠ 0) _

theorem m_le (k : Nat) : m k ≤ 2 ^ (11*k) := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ j =>
    calc
      m (j+1) = 2^10 * (j+1) := by unfold m; omega
      _ ≤ 2^10 * 2^(j+1) := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^(10 + (j+1)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^(11*(j+1)) := Nat.pow_le_pow_right (by decide) (by omega)

theorem Z_le (k : Nat) : Z k ≤ 2 ^ (1057*k) := by
  have hm := m_le k
  calc
    Z k ≤ 2^(11*k) * (2^(11*k))^2 * 2^(m k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hm (Nat.pow_le_pow_left hm 2))
    _ = 2^(11*k + 11*k*2 + m k) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ = 2^(1057*k) := by congr 1; unfold m; omega

theorem scale_target (k : Nat) : C k ^ 4 * H k = Z k ^ 8712 := by
  simp only [H, groupSize, C, c, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_add]

/-- A larger fixed exponent in the cap only changes a numerical coefficient. -/
theorem gapFor_pow (a k e : Nat) : gapFor a k ^ e = 2 ^ ((a*8712*e)*k) := by
  unfold gapFor
  rw [← Nat.pow_mul, Nat.mul_right_comm (a * 8712) k e]

theorem gapFor_ge {z a k : Nat} (h : z ≤ 2^(a*k)) : z^8712 ≤ gapFor a k := by
  have h' := Nat.pow_le_pow_left h 8712
  rw [← Nat.pow_mul, Nat.mul_right_comm a k 8712] at h'
  exact h'

theorem gap_ge_target (k : Nat) : C k ^ 4 * H k ≤ gap k := by
  rw [scale_target]
  exact gapFor_ge (Z_le k)

theorem budget_le (k : Nat) : budget k ≤ 2 ^ ((1057*8712*17)*k) :=
  Nat.le_of_eq (gapFor_pow 1057 k 17)

theorem width_le (k : Nat) : width k ≤ 2 ^ ((1057*8712*130)*k) :=
  Nat.le_of_eq (gapFor_pow 1057 k 130)

theorem gap_ge_Z (k : Nat) : Z k ≤ gap k :=
  Nat.le_trans (Nat.le_pow (Nat.succ_pos 8711)) ((scale_target k) ▸ gap_ge_target k)

theorem Z_large {k : Nat} (hk : 0 < k) :
    1024*k ≤ Z k ∧ 300000 ≤ Z k ∧ 48384*2^(m k) ≤ Z k := by
  have hm : 1024 ≤ m k := by unfold m; omega
  have hs := Nat.le_trans hm (m_le_s k)
  have hms : 300000 ≤ m k * s k := Nat.le_trans (by decide : 300000 ≤ 1024*1024)
    (Nat.mul_le_mul hm hs)
  have le : m k * s k ≤ Z k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))
  exact ⟨Nat.le_trans (Nat.le_trans (show 1024*k ≤ m k by unfold m; omega)
    (Nat.le_mul_of_pos_right _ (show 0 < s k by omega))) le,
    Nat.le_trans hms le, Nat.mul_le_mul_right _ (by omega : 48384 ≤ m k * s k)⟩

theorem gap_lower {k : Nat} (hk : 0 < k) : k ≤ gap k ∧ 300000 ≤ gap k := by
  obtain ⟨ha,hb,_⟩ := Z_large hk
  exact ⟨Nat.le_trans (by omega : k ≤ Z k) (gap_ge_Z k), Nat.le_trans hb (gap_ge_Z k)⟩

theorem gap_absorbs_constant {k : Nat} (hk : 0 < k) : 10^100 ≤ gap k := by
  have h := (Z_large hk).2.1
  calc
    10^100 ≤ (Z k)^100 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Z k)^8712 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = (C k)^4 * H k := (scale_target k).symm
    _ ≤ gap k := gap_ge_target k

theorem budget_absorbs_rim {k : Nat} (hk : 0 < k) :
    10^100 * ((gap k)^2)^8 ≤ budget k := by
  calc
    _ ≤ gap k * ((gap k)^2)^8 := Nat.mul_le_mul_right _ (gap_absorbs_constant hk)
    _ = budget k := by unfold budget; rw [← Nat.pow_mul, ← Nat.pow_succ']

/-- The sweep uses the new walk cap, so this is not the old sweepLimit. -/
def sweep (k : Nat) : Nat := (groupSize k * Z k)^3

theorem sizes {k : Nat} (hk : 0 < k) :
    4 ≤ m k ∧ 4 ≤ s k ∧ 4096 ≤ groupSize k ∧ 1 ≤ sweep k ∧
    8 * sweep k ^ 2 ≤ gap k ∧ (C k)^4 * sweep k ^ 2 ≤ gap k ∧
    256*k ≤ c k ∧ 48384 * 2^(m k) ≤ c k := by
  have hm : 1024 ≤ m k := by unfold m; omega
  have hs := Nat.le_trans hm (m_le_s k)
  obtain ⟨h1,h2,h3⟩ := Z_large hk
  have zc : Z k ≤ c k := Nat.le_pow (by decide : 0 < 32)
  have cc : c k ≤ C k := Nat.le_pow (by decide : 0 < 4)
  have cr : C k ≤ groupSize k := Nat.le_pow (by decide : 0 < 8)
  have xp : 0 < groupSize k * Z k := Nat.mul_pos (by omega) (by omega)
  have price : sweep k ^ 2 ≤ H k := by
    unfold sweep H
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right xp (by decide : 3 * 2 ≤ 8)
  have c4 : 8 ≤ (C k)^4 := Nat.le_trans (by omega : 8 ≤ C k)
    (Nat.le_pow (by decide : 0 < 4))
  exact ⟨by omega, by omega, by omega, Nat.pow_pos xp,
    Nat.le_trans (Nat.mul_le_mul c4 price) (gap_ge_target k),
    Nat.le_trans (Nat.mul_le_mul_left _ price) (gap_ge_target k),
    by omega, Nat.le_trans h3 zc⟩

theorem route_sizes {k : Nat} (hk : 0 < k) :
    8 ≤ c k ∧ 256*k ≤ c k ∧ 1 ≤ sweep k ∧ 8 * sweep k ^ 2 ≤ gap k ∧
    ((c k)^4)^4 * sweep k ^ 2 ≤ gap k ∧ 10^100 ≤ gap k := by
  obtain ⟨_,_,_,h1,h2,h3,h4,_⟩ := sizes hk
  exact ⟨by omega,h4,h1,h2,h3,gap_absorbs_constant hk⟩

end MISR.Integration
