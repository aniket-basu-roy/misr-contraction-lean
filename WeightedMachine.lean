module
/-
SPDX-License-Identifier: Apache-2.0
The machine context and compiler proof are adapted from
Lax610153Proofs.FastTimeAccuracy in Sándor Kisfaludi-Bak's
RectangleIndependentSet, revision 5efe45791efa80dfa1f3fb14acf38370afbe6f3f,
formalized by GPT-6.3 Astra and GPT-6.2 Sol. The new width computation
uses the generic capped arithmetic of PolyWidth and FastTimeCap.
-/
public import ImprovedScales
public import Lax610153Proofs.FastTimeAccuracy
@[expose] public section

namespace MISR.Integration.Weighted
open Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.BitStacks Lax610153.Ranking Lax610153.Definitions
open Lax610153.BinaryTime Lax610153.WeightedAlgorithm Lax610153.CappedWidth

/-- Shifting the rounded accuracy by two makes the geometric parameter at
least three for every positive accuracy header. -/
theorem width_ge (k : ℕ) : k + 2 ≤ width (k+2) :=
  (gap_lower (k:=k+2) (by omega)).1.trans (Nat.le_pow (by decide : 0 < 130))

theorem width_large (k : ℕ) : 2 ≤ width (k+2) :=
  (Nat.le_add_left 2 k).trans (width_ge k)

/-- Once k reaches the cap, both widths saturate. -/
theorem clamp_width (n k : ℕ) :
    min (n+1) (width (min (n+1) k + 2)) = min (n+1) (width (k+2)) := by
  rcases le_total k (n+1) with h | h
  · rw [min_eq_right h]
  · have grows (j : ℕ) : j ≤ width (j+2) := (Nat.le_add_right j 2).trans (width_ge j)
    rw [min_eq_left h, min_eq_left (grows _), min_eq_left (h.trans (grows k))]

private theorem raise_capped {I : Type} {d : Ctx I} {cap x : I → ℕ}
    (e : ℕ) (pc : Poly d cap) (px : Poly d (fun i => min (cap i) (x i))) :
    Poly d (fun i => min (cap i) (x i ^ e)) := by
  refine poly_congr (poly_cappedPow pc px (poly_const d e)) fun i => ?_
  rw [capped_pow_eq, cap_power_base]

/-- Compute the new width from the capped rounded accuracy. The program
uses four bounded powers so its unary constants never include the product
1057 * 8712 * 130. No uncapped exponential appears on the tape. -/
theorem poly_capped_width {I : Type} {d : Ctx I} {n k : I → ℕ}
    (pn : Poly d n) (pk : Poly d (fun i => min (n i+1) (k i))) :
    Poly d (fun i => min (n i+1) (width (k i+2))) := by
  have pc := poly_next pn
  have first : Poly d (fun i => min (n i+1) (2^(min (n i+1) (k i) + 2))) :=
    poly_congr (poly_cappedPow pc (poly_const d 2) (poly_add pk (poly_const d 2)))
      (fun _ => capped_pow_eq _ _ _)
  have power := raise_capped 130 pc (raise_capped 8712 pc (raise_capped 1057 pc first))
  refine poly_congr power fun i => ?_
  have split (a b j : ℕ) : 2^((a*b)*j) = ((2^j)^a)^b := by
    rw [Nat.mul_comm (a*b), Nat.pow_mul 2 j, Nat.pow_mul _ a b]
  rw [← clamp_width, width, gap, gapFor, split]

/-- The compiler only needs a polynomial procedure for the capped width,
and the lower bound used to fit the input tape in the allotted base. -/
private structure Budget where
  W : ℕ → ℕ
  large : ∀ k, 2 ≤ W k
  capped : ∀ {I : Type} {d : Ctx I} {n k : I → ℕ},
    Poly d n → Poly d (fun i => min (n i+1) (k i)) →
    Poly d (fun i => min (n i+1) (W (k i)))

private theorem table_time (v : Budget) {I : Type} {c : Ctx I} {n : I → ℕ}
    {a : I → Bool} {ε : I → ℚ} {w : ∀ i, Fin (n i) → ℚ} {B : ∀ i, Fin (n i) → Box ℚ}
    (h : Poly c (fun i => (n i,a i,ε i,List.ofFn (fun j => (B i j,w i j)))))
    (pos : ∀ i, 0 < ε i) (properR : ∀ i j, proper (rankBox (a i) (B i) j))
    (nn : ∀ i j, 0 ≤ w i j)
    (capacity : ∀ i, v.W (accuracy (ε i)) ≤ n i →
      n i ^ v.W (accuracy (ε i)) ≤ c.base i) :
    Scaled c (fun i => scans (n i) (v.W (accuracy (ε i))))
      (fun i => Lax610153.FastTime.select (v.W (accuracy (ε i))) (a i) (B i) (w i)) := by
  have pn := poly_fst h
  have pa := poly_fst (poly_snd h)
  have pe := poly_fst (poly_snd (poly_snd h))
  have pl := poly_snd (poly_snd (poly_snd h))
  have pw := v.capped (k:=fun i => accuracy (ε i)) pn (poly_rounded pn pe pos)
  exact capped_table_time_of_ranked_proper (c:=c) (n:=n) (a:=a) (B:=B) (w:=w)
    (W:=fun i => v.W (accuracy (ε i)))
    (poly_pair pn (poly_pair pa (poly_pair pw pl))) properR nn
    (fun i => v.large (accuracy (ε i))) capacity

private structure Instance where
  n : ℕ
  error : ℚ
  touch : Bool
  boxes : Fin n → Box ℚ
  weights : Fin n → ℚ
  positive : 0 < error
  rankedProper : ∀ i, proper (rankBox touch boxes i)
  nonnegative : ∀ i, 0 ≤ weights i

private def Instance.length (i : Instance) := inputLength i.error i.boxes i.weights
private def Instance.tape (i : Instance) := input i.error i.touch i.boxes i.weights
private def Instance.boundary (v : Budget) (i : Instance) := v.W (accuracy i.error)
private theorem Instance.large (v : Budget) (i : Instance) : 2 ≤ (i.boundary v) := v.large (accuracy i.error)

private def context (v : Budget) : Ctx Instance where
  base := fun i => base i.n (i.boundary v) i.length
  tape := Instance.tape
  two i := le_trans (Nat.le_add_left 2 i.length) (base_large _ _ _ (i.large v))
  fits := by
    refine ⟨4,fun i => ?_⟩
    let b := base i.n (i.boundary v) i.length
    have small : i.length + 2 ≤ b := base_large _ _ _ (i.large v)
    refine (size_input _ _ _ _).trans ?_
    change 8 * i.length ≤ b ^ 4
    rw [show (4 : ℕ) = 3+1 by rfl, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ b) 3) (by omega)

private theorem uniform (v : Budget) :
    ∃ (p : Prog) (k : ℕ), ∀ i : Instance, ∃ y,
      Rep (Lax610153.FastTime.select (i.boundary v) i.touch i.boxes i.weights) y ∧
        Eval p i.tape y (scans i.n (i.boundary v) * base i.n (i.boundary v) i.length ^ k) := by
  have read : Poly (context v) (fun i =>
      (i.n,i.touch,i.error,List.ofFn (fun j => (i.boxes j,i.weights j)))) := by
    apply poly_change (poly_tape (context v))
    intro i t h
    change i.tape = t at h
    subst t
    exact input_code _ _ _ _
  exact table_time v (c:=context v) (n:=Instance.n) (a:=Instance.touch) (ε:=Instance.error)
    (B:=Instance.boxes) (w:=Instance.weights) read
    Instance.positive Instance.rankedProper Instance.nonnegative
    (fun i h => base_room _ _ _ h)

private theorem machine_of (v : Budget) :
    ∃ (p : Code) (d : ℕ), 0 < d ∧
      ∀ {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      0 < ε → (∀ i, proper (rankBox a B i)) → (∀ i, 0 ≤ w i) →
      let W := v.W (accuracy ε)
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength ε B w)
      ∃ y t, Rep (Lax610153.FastTime.select W a B w) y ∧
        execute fuel p (initial (bits (input ε a B w))) = some (initial (bits y),t) ∧ t ≤ fuel := by
  obtain ⟨p,k,eval⟩ := uniform v
  refine ⟨compile p,k+6,by omega,?_⟩
  intro n ε a B w pos ok nn W fuel
  let i : Instance := ⟨n,ε,a,B,w,pos,ok,nn⟩
  obtain ⟨y,rep,code⟩ := eval i
  obtain ⟨t,time,exec⟩ := stack_compile code
  have fit : t ≤ fuel := time.trans (absorb_compile n W i.length k (i.large v))
  exact ⟨y,t,rep,execute_ok exec fit,fit⟩

/-- One binary program takes the ordinary rational accuracy header,
computes the capped width and executes the ranked rectangle table. -/
theorem machine :
    ∃ (p : Code) (d : ℕ), 0 < d ∧
      ∀ {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      0 < ε → (∀ i, proper (rankBox a B i)) → (∀ i, 0 ≤ w i) →
      let W := MISR.Integration.width (accuracy ε + 2)
      let fuel := Lax610153.BinaryTime.allowance d n W (inputLength ε B w)
      ∃ y t, Rep (Lax610153.FastTime.select W a B w) y ∧
        execute fuel p (initial (bits (input ε a B w))) = some (initial (bits y),t) ∧ t ≤ fuel :=
  machine_of ⟨fun k => width (k+2),width_large,poly_capped_width⟩

end MISR.Integration.Weighted
