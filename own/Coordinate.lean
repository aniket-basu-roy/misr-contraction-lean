module
public import Winners

/-!
# Orientation of the recovered row parameter

The boundary conventions are inherited from the physical point sets.
A decreasing pending leg and a decreasing row chart give an increasing
incidence parameter. No choice is made about ownership at a cut.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}

namespace Pending
variable (H : Pending D m L) {s : Signature m N}

noncomputable def coordinate (j : Fin m) (r : Bool) (x : D) (h : H.cell s x) : U :=
  Classical.choose (H.incident h j r)

theorem coordinate_spec (j : Fin m) (r : Bool) (x : D) (h : H.cell s x) :
    let S := (L j.val).rows (s j r).1
    S.dom (H.coordinate j r x h) ∧
      S.level (S.lastRow (s j r).2) (H.coordinate j r x h) = H.pair.level r x := by
  have e := Classical.choose_spec (H.incident h j r)
  exact ⟨e.1,congrArg (fun a : Copy P Y => a.1.2) e.2.1⟩

theorem coordinate_inj (j : Fin m) (r : Bool) {x y : D} (hx : H.cell s x) (hy : H.cell s y)
    (e : H.coordinate j r x hx = H.coordinate j r y hy) : x = y := by
  apply H.pair.inject r _ _ hx.1 hy.1
  rw [← (H.coordinate_spec j r x hx).2,← (H.coordinate_spec j r y hy).2,e]

variable [Std.IsLinearOrder U] [Std.IsLinearOrder Y]

/-- Forward means increasing on the original domain, backward means decreasing. -/
theorem coordinate_order (s : Signature m N) (j : Fin m) (r : Bool) :
    (∀ x y (hx : H.cell s x) (hy : H.cell s y), x ≤ y →
      H.coordinate j r x hx ≤ H.coordinate j r y hy) ∨
    (∀ x y (hx : H.cell s x) (hy : H.cell s y), x ≤ y →
      H.coordinate j r y hy ≤ H.coordinate j r x hx) := by
  let S := (L j.val).rows (s j r).1
  let i := S.lastRow (s j r).2
  have forward (inc : ∀ ⦃x y⦄, S.dom x → S.dom y → x ≤ y → S.level i x ≤ S.level i y)
      (x y : D) (hx : H.cell s x) (hy : H.cell s y) (le : H.pair.level r x ≤ H.pair.level r y) :
      H.coordinate j r x hx ≤ H.coordinate j r y hy := by
    obtain ⟨dx,ex⟩ := H.coordinate_spec j r x hx
    obtain ⟨dy,ey⟩ := H.coordinate_spec j r y hy
    rcases (Std.le_total : H.coordinate j r x hx ≤ H.coordinate j r y hy ∨ H.coordinate j r y hy ≤ H.coordinate j r x hx) with h|h
    · exact h
    · rw [← ex,← ey] at le
      have e := S.inject i (S.last_le _) _ _ dx dy (Std.le_antisymm le (inc dy dx h))
      rw [e]; exact Std.le_refl _
  have backward (dec : ∀ ⦃x y⦄, S.dom x → S.dom y → x ≤ y → S.level i y ≤ S.level i x)
      (x y : D) (hx : H.cell s x) (hy : H.cell s y) (le : H.pair.level r y ≤ H.pair.level r x) :
      H.coordinate j r x hx ≤ H.coordinate j r y hy := by
    obtain ⟨dx,ex⟩ := H.coordinate_spec j r x hx
    obtain ⟨dy,ey⟩ := H.coordinate_spec j r y hy
    rcases (Std.le_total : H.coordinate j r x hx ≤ H.coordinate j r y hy ∨ H.coordinate j r y hy ≤ H.coordinate j r x hx) with h|h
    · exact h
    · rw [← ex,← ey] at le
      have e := S.inject i (S.last_le _) _ _ dx dy (Std.le_antisymm (dec dy dx h) le)
      rw [e]; exact Std.le_refl _
  rcases S.oriented i (S.last_le _) with plus|minus <;>
    rcases H.pair.order r with up|down
  · exact Or.inl (fun x y hx hy le => forward plus x y hx hy (up hx.1 hy.1 le))
  · exact Or.inr (fun x y hx hy le => forward plus y x hy hx (down hx.1 hy.1 le))
  · exact Or.inr (fun x y hx hy le => backward minus y x hy hx (up hx.1 hy.1 le))
  · exact Or.inl (fun x y hx hy le => backward minus x y hx hy (down hx.1 hy.1 le))

end Pending
end MISR.Walk.Overlay
