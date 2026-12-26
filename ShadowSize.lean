module
public import Bottleneck
@[expose] public section

namespace MISR.Integration
set_option exponentiation.threshold 9000
open Lax610153.Versions (base)

/-- Use the spare power in H to cover the rounded number of auxiliary slots. -/
def K (k : ℕ) := (groupSize k * Z k)^4

theorem shadow_room {k : ℕ} (hk : 0 < k) :
    8 ≤ c k ∧ 256*k ≤ c k ∧ 4096 ≤ groupSize k ∧ 1 ≤ K k ∧
    8*K k^2 ≤ gap k ∧ ((c k)^4)^4*K k^2 ≤ gap k ∧ 10^100 ≤ gap k := by
  obtain ⟨_,_,big,_,_,_,cc,_⟩ := sizes hk
  have cost : ((c k)^4)^4*K k^2 ≤ gap k := by
    unfold K
    rw [← Nat.pow_mul (groupSize k * Z k) 4 2]
    exact gap_ge_target k
  have z := (Z_large hk).2.1
  have high : 8 ≤ ((c k)^4)^4 := le_trans (by omega : 8 ≤ c k)
    (le_trans (Nat.le_pow (by decide : 0 < 4)) (Nat.le_pow (by decide : 0 < 4)))
  have kp : 1 ≤ K k := Nat.pow_pos (Nat.mul_pos (by omega : 0 < groupSize k)
    (by omega : 0 < Z k))
  exact ⟨by omega,cc,big,kp,(Nat.mul_le_mul_right _ high).trans cost,cost,
    gap_absorbs_constant hk⟩

/-- One active version and h-1 idle versions suffice for a single geometric
sweep. h is chosen separately from the omission count m. -/
structure Slots (k h : ℕ) : Prop where
  min : 4 ≤ h
  max : h ≤ 3 * m k
  fits : s k * 2^(m k) < (base (s k))^(h-1)
  price : 48384 * (base (s k))^h ≤ c k
  sweep : (groupSize k * (h*s k*(base (s k))^h))^3 ≤ K k

theorem slots_exist {k : ℕ} (hk : 0 < k) : ∃ h, Slots k h := by
  classical
  let b := base (s k)
  have hm : 1024 ≤ m k := by unfold m; omega
  have hs : 1024 ≤ s k := hm.trans (m_le_s k)
  have z := (Z_large hk).2.1
  have pos : 0 < Z k := by omega
  have sz : s k ≤ Z k := (Nat.le_mul_of_pos_left _ (by omega : 0 < m k)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
  have bmin : 2 ≤ b := (by decide : 2 ≤ 20).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < s k)))
  have bmax : b ≤ Z k ^ 4 := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul (by omega : 20 ≤ Z k) (Nat.pow_le_pow_left sz _)
  have plenty : Z k < b^(2*m k) :=
    (Z_le k).trans_lt ((Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show 1057*k < 2*m k by unfold m; omega)).trans_le (Nat.pow_le_pow_left bmin _))
  have ex : ∃ i, Z k < b^i := ⟨_,plenty⟩
  let p := Nat.find ex
  have lo : Z k < b^p := Nat.find_spec ex
  have hi : p ≤ 2*m k := Nat.find_min' ex plenty
  have prev : b^p ≤ Z k * b := by
    have pp : 0 < p := by
      by_contra! h
      rw [show p = 0 by omega, Nat.pow_zero] at lo
      omega
    have prev : b^(p-1) ≤ Z k := Nat.not_lt.mp (Nat.find_min ex (show p-1 < p by omega))
    have em := Nat.mul_le_mul_right b prev
    rw [← Nat.pow_succ, show (p-1).succ = p by omega] at em
    exact em
  have bp : b^(p+4) ≤ Z k^21 := by
    calc
      b^(p+4) = b^p*b^4 := Nat.pow_add _ _ _
      _ ≤ Z k * (Z k^4) * (Z k^4)^4 :=
        Nat.mul_le_mul (prev.trans (Nat.mul_le_mul_left _ bmax)) (Nat.pow_le_pow_left bmax _)
      _ = Z k^21 := by rw [← Nat.pow_succ',← Nat.pow_mul,← Nat.pow_add]
  have hz : p+4 ≤ Z k := by
    have hp := (Z_large hk).2.1
    have hmul : m k * s k ≤ Z k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    have ha := Nat.mul_le_mul_left (m k) hs
    omega
  refine ⟨p+4,by omega,by omega,?_,?_,?_⟩
  · have cargo : s k * 2^(m k) ≤ Z k :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0 < m k))
    exact (cargo.trans_lt lo).trans_le (Nat.pow_le_pow_right (by omega : 0 < b) (by omega))
  · calc
      48384 * (base (s k))^(p+4) ≤ Z k * Z k^21 := Nat.mul_le_mul (by omega) bp
      _ = Z k^22 := Nat.pow_succ'.symm
      _ ≤ c k := Nat.pow_le_pow_right pos (by decide : 22 ≤ 32)
  · have gr : groupSize k = Z k^1024 := by
      unfold groupSize C c
      rw [← Nat.pow_mul,← Nat.pow_mul]
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left (groupSize k)
      (Nat.mul_le_mul (Nat.mul_le_mul hz sz) bp)) 3).trans
    unfold K
    rw [gr, ← Nat.pow_two,← Nat.pow_add,← Nat.pow_add,← Nat.pow_succ,
        ← Nat.pow_mul,← Nat.pow_mul]
    exact Nat.pow_le_pow_right pos (by decide)

end MISR.Integration
