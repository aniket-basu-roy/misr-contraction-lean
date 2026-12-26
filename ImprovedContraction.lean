module
public import ImprovedScales
@[expose] public section

/-!
# Contraction accounting in the improved scale parameters

These statements turn local count bounds into one bound across all the
rounds at one scale. No geometric hypotheses are discharged here.
-/

namespace MISR.Integration

/-- Padded size counts a fixed number of panels and unsupported arms, as
well as the strips and pending intervals. -/
theorem list_step {M S P A K D T U : Nat} (pad : Nat) (hm : 2 ≤ M)
    (hatoms : A ≤ P + 2*S) (hfringe : K ≤ (2*M+4)*A)
    (hcells : D ≤ 9*K) (hstrip : T ≤ S + 3*M*(A + D)) (hleft : U ≤ D) :
    pad + T + U ≤ 512*M^2*(pad + S + P) := by
  let X := pad + S + P
  have ha : A ≤ 2*X := by unfold X; omega
  have hk : K ≤ 8*(M*X) := by
    calc
      K ≤ (2*M+4)*A := hfringe
      _ ≤ (4*M)*(2*X) := Nat.mul_le_mul (by omega) ha
      _ = _ := by
        rw [show (8 : Nat) = 4*2 by decide]
        ac_rfl
  have hM : X ≤ M*X := Nat.le_mul_of_pos_left _ (by omega)
  have hMM : M*X ≤ M*(M*X) := Nat.mul_le_mul_left _ hM
  have hab : A + D ≤ 74 * (M*X) := by omega
  have hop : 3*M*(A+D) ≤ 222*(M*(M*X)) := by
    calc
      _ ≤ 3*M*(74*(M*X)) := Nat.mul_le_mul_left _ hab
      _ = _ := by
        rw [show (222 : Nat) = 3*74 by decide]
        ac_rfl
  have hp : pad + S ≤ X := by unfold X; omega
  change pad + T + U ≤ 512*M^2*X
  rw [Nat.pow_two, Nat.mul_assoc 512, Nat.mul_assoc M]
  omega

/-- We take two rounds per bit of M. At powers of two this is two
rounds more than twice the ceiling logarithm. -/
def rounds (M : Nat) : Nat := 2 * (M.log2+1)

private theorem bit_square {n : Nat} (hn : 10 ≤ n) :
    6*((n+1)*(n+1)) ≤ 2^n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction t with
  | zero => decide
  | succ t ih =>
    let j := 10 + t + 1
    have hj : 3 ≤ j := by unfold j; omega
    have hp : 3*j ≤ j*j := Nat.mul_le_mul_right j hj
    change 6*(j*j) ≤ 2^(10+t) at ih
    change 6*((j+1)*(j+1)) ≤ 2^(10+t+1)
    rw [Nat.succ_mul j (j+1), Nat.mul_succ j j, Nat.pow_succ]
    omega

theorem rounds_overhead {M : Nat} (hm : 1024 ≤ M) :
    (512*M^2)^rounds M ≤ 2^M := by
  let j := M.log2+1
  have lo : 10 ≤ M.log2 := by
    apply Nat.le_of_not_gt
    intro bad
    have h := (Nat.log2_lt (by omega : M ≠ 0)).mp bad
    omega
  have bit : 6*(j*j) ≤ M :=
    Nat.le_trans (bit_square lo) (Nat.log2_self_le (by omega))
  have lim : M ≤ 2^j := Nat.le_of_lt Nat.lt_log2_self
  have cube : 512*M^2 ≤ M^3 := by
    rw [Nat.pow_succ' (m := M) (n := 2)]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ ((2^j)^3)^(2*j) :=
      Nat.pow_le_pow_left (Nat.le_trans cube (Nat.pow_le_pow_left lim _)) _
    _ = 2^((j*3)*(2*j)) := by rw [Nat.pow_mul _ (j*3), Nat.pow_mul 2 j]
    _ = 2^(6*(j*j)) := by
      rw [show (6 : Nat) = 3*2 by decide]
      congr 1
      ac_rfl
    _ ≤ 2^M := Nat.pow_le_pow_right (by decide) bit

/-- The extra two rounds at exact powers of two are unnecessary. -/
theorem overhead_at_most {M t : Nat} (hm : 1024 ≤ M) (ht : t ≤ rounds M) :
    (512*M^2)^t ≤ 2^M := by
  have hpos : 0 < 512*M^2 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  exact Nat.le_trans (Nat.pow_le_pow_right hpos ht) (rounds_overhead hm)

/-- Numeric hypotheses for a single round. -/
structure Counts (M S P T U : Nat) where
  atoms : Nat
  fringe : Nat
  cells : Nat
  overlay : atoms ≤ P + 2*S
  split : fringe ≤ (2*M+4)*atoms
  decisions : cells ≤ 9*fringe
  rebuild : T ≤ S + 3*M*(atoms + cells)
  pending : U ≤ cells

theorem list_growth {M t : Nat} (hm : 1024 ≤ M) (ht : t ≤ rounds M)
    (pad : Nat) (S P : Nat → Nat)
    (data : ∀ i, i < t → Counts M (S i) (P i) (S (i+1)) (P (i+1))) :
    pad + S t + P t ≤ 2^M*(pad + S 0 + P 0) := by
  suffices pad + S t + P t ≤ (512*M^2)^t*(pad + S 0 + P 0) from
    Nat.le_trans this (Nat.mul_le_mul_right _ (overhead_at_most hm ht))
  clear ht
  induction t with
  | zero => simp
  | succ t ih =>
    let d := data t (Nat.lt_succ_self t)
    have step := list_step pad (by omega : 2 ≤ M)
      d.overlay d.split d.decisions d.rebuild d.pending
    have prev := ih (fun i hi => data i (by omega))
    rw [Nat.pow_succ', Nat.mul_assoc]
    exact Nat.le_trans step (Nat.mul_le_mul_left _ prev)

/-- At most 2^(30m) overhead in the transfer, 2^m in the rounds and 2^m
in converting lists to rows together fit the prescribed coefficient c. -/
theorem contraction_scale {k t q b out : Nat} (hk : 0 < k)
    (ht : t ≤ rounds (m k)) (pad : Nat) (S P : Nat → Nat)
    (initial : pad + S 0 + P 0 ≤ 2^(30*m k)*(q+b))
    (data : ∀ i, i < t → Counts (m k) (S i) (P i) (S (i+1)) (P (i+1)))
    (rows : out ≤ 2^(m k)*(pad + S t + P t)) :
    out ≤ c k * (q+b) := by
  have hm : 1024 ≤ m k := by unfold m; omega
  have growth := list_growth hm ht pad S P data
  have cap : 2^(m k) ≤ Z k :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega : 0 < m k)
      (Nat.le_trans (show 1 ≤ m k by omega) (m_le_s k)))
  calc
    out ≤ 2^(m k)*(pad + S t + P t) := rows
    _ ≤ 2^(m k)*(2^(m k)*(2^(30*m k)*(q+b))) :=
      Nat.mul_le_mul_left _ (Nat.le_trans growth (Nat.mul_le_mul_left _ initial))
    _ = (2^(m k))^32 * (q+b) := by
      rw [← Nat.mul_assoc (2^(m k)) (2^(30*m k)), ← Nat.mul_assoc,
        ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul]
      congr 2
      omega
    _ ≤ c k * (q+b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap 32)

end MISR.Integration
