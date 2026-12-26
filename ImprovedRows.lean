module
/-
Adapted from Lax 610153, proofs/Lax610153Proofs/ExplicitFactor.lean, commit
5efe45791efa80dfa1f3fb14acf38370afbe6f3f of kbsandor/RectangleIndependentSet.
Apache-2.0, see the upstream Rectangles/LICENSE.
Changes: arbitrary admissible cap, elementary Nat proofs, and specialization
to the cap 2^m. This estimates one algebraic factor and does not prove that a
particular geometric update satisfies the corresponding recurrence.
-/
public import ImprovedScales
public import Lax610153.RowAccounting
@[expose] public section

namespace MISR.Integration
open Lax610153.Versions (base)
open Lax610153.RowAccounting

private def Growth (z c p n : Nat) := n ≤ c * z ^ p

private theorem growth_const (z c : Nat) : Growth z c 0 c := by
  simp [Growth]

private theorem growth_atom {z n : Nat} (h : n ≤ z) : Growth z 1 1 n := by
  simpa [Growth] using h

private theorem growth_add {z a b c d p q : Nat} (one : 1 ≤ z)
    (ha : Growth z c p a) (hb : Growth z d q b) : Growth z (c + d) (max p q) (a + b) := by
  unfold Growth at *
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one (Nat.le_max_left _ _))))
    (Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right one (Nat.le_max_right _ _))))

private theorem growth_mul {z a b c d p q : Nat}
    (ha : Growth z c p a) (hb : Growth z d q b) : Growth z (c * d) (p + q) (a * b) := by
  unfold Growth at *
  rw [Nat.pow_add]
  calc
    a * b ≤ (c * z ^ p) * (d * z ^ q) := Nat.mul_le_mul ha hb
    _ = _ := by ac_rfl

private theorem growth_pow {z a c p : Nat} (ha : Growth z c p a) (q : Nat) :
    Growth z (c ^ q) (p * q) (a ^ q) := by
  unfold Growth at *
  rw [Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left ha q

/-- The explicit one-level factor fits the power used in the first
recurrence when the manuscript's lower bounds on the parameters hold. -/
theorem factor_of_cap (m s : Nat) (hm : 4 ≤ m) (hs : 4 ≤ s)
    (k : Nat) (baseK : base s ≤ k) :
    fullFactor m s k ≤ (m * s * k) ^ 32 := by
  let Z := m * s * k
  have baseLarge : 320 ≤ base s := Nat.le_trans (by decide : 320 ≤ 20 * 4^3) (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hs 3))
  have kLarge : 320 ≤ k := Nat.le_trans baseLarge baseK
  have ZLarge : 512 ≤ Z := by
    calc
      512 ≤ 4 * 4 * 320 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hm hs) kLarge
  have one : 1 ≤ Z := by omega
  have mZ : m ≤ Z := by
    calc
      m = m * 1 * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) (by omega)
  have sZ : s ≤ Z := by
    calc
      s = 1 * s * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right s (by omega)) (by omega)
  have kZ : k ≤ Z := by
    calc
      k = 1 * 1 * k := by simp
      _ ≤ _ := Nat.mul_le_mul_right k (Nat.mul_le_mul (by omega) (by omega))
  let c := growth_const Z
  let add := @growth_add Z
  let mul := @growth_mul Z
  have M := growth_atom mZ
  have S := growth_atom sZ
  have K := growth_atom kZ
  have B := growth_atom (Nat.le_trans baseK kZ)
  have K1 := add one K (c 1)
  have chart {a d p : Nat} (h : Growth Z d p a) :
      Growth Z (24 * (d + 2) + 6) p (chartCoefficient a) := by
    simpa [chartCoefficient] using add one (mul (c 24) (add one h (c 2))) (c 6)
  have divisions := add one (mul (c 6) (add one K (add one (c 12) (c 3)))) (c 1)
  have source := chart (add one (c 1) (mul divisions (mul (c 2) K)))
  have rows := mul (growth_pow K1 2) (chart (add one (add one (c 1) source) (c 1)))
  have insertion := mul (c 2) (add one (chart (c 2)) (add one (mul (c 24) (mul M rows)) (c 6)))
  have overlay := add one (chart (add one (mul (c 2) rows) insertion)) (chart insertion)
  have bank := mul (c 2) (add one overlay (mul (c 2) (mul (add one K (c 2)) overlay)))
  have cycle := mul (mul (add one (mul (mul (c 2) S) K1) (c 1)) bank) (mul S K1)
  have formal := add one (mul (c 2) rows) (mul (c 2)
    (add one (chart insertion) (mul (mul (c 4) (add one (mul (mul (c 4) S) K1) (c 2))) bank)))
  have residual := add one (mul (c 48) (add one (add one formal (mul (c 2) cycle)) (c 2))) (c 24)
  have path := mul (growth_pow (add one (mul B K1) (c 1)) 2)
    (add one (mul (c 24) (add one (add one residual (mul (c 2) cycle)) (c 2))) (c 12))
  have update := add one (add one cycle (mul (c 2) path)) divisions
  have level := add one (c 57248) (mul update (c 85872))
  have row := add one (c 1) (mul M (add one
    (mul (growth_pow K1 2) (add one (mul (c 24) (add one
      (add one (c 1) (mul (c 2) K)) (c 2))) (c 12))) K))
  have full := mul row (mul level (c 2))
  have coefficient : 2840873517164798037308480 ≤ Z ^ 14 :=
    Nat.le_trans (show 2840873517164798037308480 ≤ 512 ^ 14 by decide) (Nat.pow_le_pow_left ZLarge 14)
  calc
    fullFactor m s k ≤ 2840873517164798037308480 * Z ^ 18 := full
    _ ≤ Z ^ 14 * Z ^ 18 := Nat.mul_le_mul_right _ coefficient
    _ = _ := (Nat.pow_add Z 14 18).symm

theorem base_le_cap {k : Nat} (hk : 0 < k) : base (s k) ≤ 2^(m k) := by
  calc
    base (s k) = 20 * ((m k)^2)^3 := rfl
    _ ≤ 2^5 * ((2^(11*k))^2)^3 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (m_le k) 2) 3)
    _ = 2^(5 + (11*k*2)*3) := by rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_assoc (11*k) 2 3]
    _ ≤ 2^(m k) := Nat.pow_le_pow_right (by decide) (by unfold m; omega)

theorem improved_fullFactor {k : Nat} (hk : 0 < k) :
    fullFactor (m k) (s k) (2^(m k)) ≤ c k :=
  factor_of_cap _ _ (sizes hk).1 (sizes hk).2.1 _ (base_le_cap hk)

end MISR.Integration
