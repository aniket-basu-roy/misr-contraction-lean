module
public import Competition

/-! # Exact rational probability of selection of one point

The probability is the fraction of all strict orders in which the
point is selected. All different points use the same priority draw.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
open Priority
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

open scoped Classical

theorem fraction {k w n : Nat} (pk : 0 < k) (pn : 0 < n) (e : n = k*w) :
    (w : Rat) / n = 1 / (k : Rat) := by
  have nz : (n : Rat) ≠ 0 := fun a => (Nat.ne_of_gt pn) (Rat.natCast_eq_zero_iff.mp a)
  have kz : (k : Rat) ≠ 0 := fun a => (Nat.ne_of_gt pk) (Rat.natCast_eq_zero_iff.mp a)
  have step : 1 / (k : Rat) * (n : Rat) = w := by
    rw [e,Rat.natCast_mul,← Rat.mul_assoc,Rat.div_mul_cancel kz,Rat.one_mul]
  have h : 1 / (k : Rat) * (n : Rat) / (n : Rat) = 1 / (k : Rat) :=
    Rat.mul_div_cancel nz
  rwa [step] at h

noncomputable def chance (W : Policy J X m N) (atoms : List B.Atom) (p : B.Point) : Rat :=
  ((orders atoms).countP (fun π => decide (Selected W π p)) : Rat) / (orders atoms).length

theorem chance_eq (W : Policy J X m N) (atoms : List B.Atom)
    (nd : atoms.Nodup) (all : ∀ a, a ∈ atoms) (p : B.Point) :
    chance W atoms p = 1 / (((rivals atoms (Rival W p)).length + 1 : Nat) : Rat) := by
  obtain ⟨_,pos,h,_⟩ := probability W atoms nd all p
  exact fraction (Nat.succ_pos _) pos h

theorem one_third (W : Policy J X m N) (atoms : List B.Atom)
    (nd : atoms.Nodup) (all : ∀ a, a ∈ atoms) (p : B.Point) :
    (1:Rat)/3 ≤ chance W atoms p := by
  rw [chance_eq W atoms nd all p]
  have bound := (probability W atoms nd all p).1
  let d := (rivals atoms (Rival W p)).length + 1
  have hd : 0 < (d : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have h3 : 0 < ((3:Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have dn : (d : Rat) ≠ 0 := fun e => Nat.succ_ne_zero _ (Rat.natCast_eq_zero_iff.mp e)
  have tn : ((3:Nat) : Rat) ≠ 0 := fun e => absurd (Rat.natCast_eq_zero_iff.mp e) (by decide)
  rw [Rat.natCast_ofNat] at h3 tn
  have g : (d : Rat) ≤ 3 := by
    have step : (d : Rat) ≤ ((3 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.succ_le_succ bound)
    rwa [Rat.natCast_ofNat] at step
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel dn]
  apply Rat.le_of_mul_le_mul_right _ h3
  rw [Rat.mul_assoc,Rat.mul_comm (d : Rat),← Rat.mul_assoc,Rat.div_mul_cancel tn,
    Rat.one_mul,Rat.one_mul]
  exact g

end MISR.Walk.Overlay.Plan
