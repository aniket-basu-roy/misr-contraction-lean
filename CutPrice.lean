module
public import CutBase
@[expose] public section

/-! The price argument of MixedPrice.lean, with s refined pieces charged
to each original slice. This uses one more power of 2^m in the tiling
estimate and still leaves a spare power for the sum with cyclic rows. -/

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions Lax610153.StripBounds
variable {B : Cell} {A T : Source B} {m s z k q b a d : ℕ}
    {r : Record A m s} {u : Record T m s}

theorem splitPrice_le
    (src : previousSize A + r.D.ncard ≤ q) (hz : z ≤ 2*q)
    (step : a ≤ 476 * previousSize A + 28624 * b)
    (next : previousSize T + u.D.ncard ≤ r.D.ncard + 952 * previousSize A + 57248 * b)
    (hk : k ≤ 2^m) (hm : 1024 ≤ m) (hs : s ≤ 2^m)
    (hd : d ≤ 6 * (z*k + (12*a + 3*A.U.ncard)) + z) :
    let w := mixedPrice r z a k (d*s)
    let l := s*k
    (l+1)^2 * (24*(w+2*(w*l)+2*u.D.ncard)+12*T.U.ncard) + w*l ≤
      2^(15*m)*(q+b) := by
  intro w l
  let h := 2^m
  let X := q+b
  let Y (i : ℕ) := h^i * X
  have large : 100000 ≤ h :=
    (by decide : 100000 ≤ 2^17).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have grow (i : ℕ) : 100000 * Y i ≤ Y (i+1) := by
    unfold Y
    rw [Nat.pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ large
  have src' : A.U.ncard ≤ X := by unfold previousSize at src; unfold X; omega
  have old : z ≤ 2*X := by unfold X; omega
  have link : a ≤ Y 1 := by
    have := grow 0; simp only [Nat.reduceAdd] at this
    simp only [Y, Nat.pow_zero,Nat.one_mul] at this ⊢
    unfold X at this ⊢
    omega
  have dest : T.U.ncard + u.D.ncard ≤ Y 1 := by
    have := grow 0; simp only [Nat.reduceAdd] at this
    simp only [Y,Nat.pow_zero,Nat.one_mul] at this ⊢
    unfold previousSize at next src
    unfold X at this ⊢
    omega
  have low : 100000*X ≤ Y 1 := by simpa only [Y,Nat.pow_zero,Nat.one_mul] using grow 0
  have oldK : z*k ≤ 2 * Y 1 := by
    apply (Nat.mul_le_mul old hk).trans
    simp only [Y,Nat.pow_one,h, Nat.mul_assoc, Nat.mul_comm X]
    exact Nat.le_refl _
  have divs : d ≤ Y 2 := by have := grow 1; simp only [Nat.reduceAdd] at this; omega
  have cells : d*s ≤ Y 3 := by
    rw [Nat.mul_comm d s]
    apply (Nat.mul_le_mul hs divs).trans
    unfold Y
    rw [(show h ^ 3 = h * h ^ 2 from Nat.pow_succ'),Nat.mul_assoc]
  have split : d*s*(2*k) ≤ 2*Y 4 := by
    rw [Nat.mul_left_comm (d*s) 2 k, Nat.mul_comm (d*s) k]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul hk cells).trans
    unfold Y
    rw [(show h ^ 4 = h * h ^ 3 from Nat.pow_succ'),Nat.mul_assoc]
  have rD : r.D.ncard ≤ X := by unfold X; omega
  have cost : w ≤ Y 5 := by
    have := grow 3; simp only [Nat.reduceAdd] at this
    have h12 := grow 1; simp only [Nat.reduceAdd] at h12
    have h23 := grow 2; simp only [Nat.reduceAdd] at h23
    have h45 := grow 4; simp only [Nat.reduceAdd] at h45
    unfold w mixedPrice chartSize
    omega
  have length : l ≤ h^2 := (Nat.mul_le_mul hs hk).trans (Nat.pow_two _).symm.le
  have prod : w*l ≤ Y 7 := by
    apply (Nat.mul_le_mul cost length).trans
    unfold Y
    rw [Nat.mul_right_comm, ← Nat.pow_add]
  have account : 24*(w+2*(w*l)+2*u.D.ncard)+12*T.U.ncard ≤ Y 8 := by
    have h12 := grow 1; simp only [Nat.reduceAdd] at h12
    have h23 := grow 2; simp only [Nat.reduceAdd] at h23
    have h34 := grow 3; simp only [Nat.reduceAdd] at h34
    have h45 := grow 4; simp only [Nat.reduceAdd] at h45
    have h56 := grow 5; simp only [Nat.reduceAdd] at h56
    have h67 := grow 6; simp only [Nat.reduceAdd] at h67
    have h78 := grow 7; simp only [Nat.reduceAdd] at h78
    omega
  have pl : l+1 ≤ h^3 := by
    have high := Nat.mul_le_mul_left (h^2) large
    have pos : 0 < h^2 := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    omega
  have main : (l+1)^2 * (24*(w+2*(w*l)+2*u.D.ncard)+12*T.U.ncard) ≤ Y 14 := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left pl 2) account).trans
    unfold Y
    rw [← Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_add]
  have aux : w*l ≤ Y 14 :=
    prod.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have total : (l+1)^2 * (24*(w+2*(w*l)+2*u.D.ncard)+12*T.U.ncard) + w*l ≤ Y 15 := by
    have h2 := grow 14; simp only [Nat.reduceAdd] at h2
    omega
  simpa only [Y,h,X,← Nat.pow_mul,Nat.mul_comm m 15] using total

end MISR.Integration.Destination.Native
