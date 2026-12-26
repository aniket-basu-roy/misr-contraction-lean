module
public import Coordinate

/-!
# Parameter ranges of a fixed slot on an atom

The old PairMap only requires oriented injections. For convexity of
the image we use the interval-image part of a full link bijection.
Neither endpoint membership nor a positive extent is required.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending
variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
    (H : Pending D m L)

def imageAt (s : Signature m N) (j : Fin m) (r : Bool) (u : U) : Prop :=
  ∃ x, ∃ h : H.cell s x, H.coordinate j r x h = u

def FullLegs : Prop := ∀ r, ConvexI (fun y => ∃ x, H.pair.dom x ∧ H.pair.level r x = y)

/-- The exact range is the pullback of the pending levels on this
atom along the selected old terminal's level map. -/
theorem imageAt_iff (s : Signature m N) (j : Fin m) (r : Bool) (u : U) :
    let S := (L j.val).rows (s j r).1
    H.imageAt s j r u ↔ S.dom u ∧
      ∃ x, H.cell s x ∧ H.pair.level r x = S.level (S.lastRow (s j r).2) u := by
  intro S
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a,b⟩ := H.coordinate_spec j r x hx
    exact ⟨a,x,hx,b.symm⟩
  · rintro ⟨hu,x,hx,eq⟩
    obtain ⟨a,b⟩ := H.coordinate_spec j r x hx
    exact ⟨x,hx,S.inject _ (S.last_le (s j r).2) _ _ a hu (b.trans eq)⟩

variable [Std.IsLinearOrder D] [Std.IsLinearOrder Y]

/-- An oriented bijection onto an interval maps any subinterval to an
interval. Its inverse reflects the order in one of the two directions. -/
theorem leg_image_convex (full : H.FullLegs) (s : Signature m N) (r : Bool) :
    ConvexI (fun y => ∃ x, H.cell s x ∧ H.pair.level r x = y) := by
  rintro a b c ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ ab bc
  obtain ⟨y,dy,rfl⟩ := full r ⟨x,hx.1,rfl⟩ ⟨z,hz.1,rfl⟩ ab bc
  refine ⟨y,?_,rfl⟩
  rcases H.pair.order r with inc | dec
  · have inv (p q : D) (hp : H.pair.dom p) (hq : H.pair.dom q)
        (le : H.pair.level r p ≤ H.pair.level r q) : p ≤ q := by
      rcases (Std.le_total : p ≤ q ∨ q ≤ p) with l|l
      · exact l
      · have eq := H.pair.inject r p q hp hq (Std.le_antisymm le (inc hq hp l))
        rw [eq]; exact Std.le_refl _
    exact H.cell_convex s hx hz (inv _ _ hx.1 dy ab) (inv _ _ dy hz.1 bc)
  · have inv (p q : D) (hp : H.pair.dom p) (hq : H.pair.dom q)
        (le : H.pair.level r p ≤ H.pair.level r q) : q ≤ p := by
      rcases (Std.le_total : q ≤ p ∨ p ≤ q) with l|l
      · exact l
      · have eq := H.pair.inject r p q hp hq (Std.le_antisymm le (dec hp hq l))
        rw [eq]; exact Std.le_refl _
    exact H.cell_convex s hz hx (inv _ _ dy hz.1 bc) (inv _ _ hx.1 dy ab)

/-- The range of the recovered row parameter is an interval. -/
theorem imageAt_convex (full : H.FullLegs) (s : Signature m N) (j : Fin m) (r : Bool) :
    ConvexI (H.imageAt s j r) := by
  let S := (L j.val).rows (s j r).1
  have pull := pull_interval S.convex (H.leg_image_convex full s r)
    (S.oriented _ (S.last_le (s j r).2))
  intro u v w hu hw uv vw
  exact (H.imageAt_iff s j r v).mpr
    (pull ((H.imageAt_iff s j r u).mp hu) ((H.imageAt_iff s j r w).mp hw) uv vw)

end MISR.Walk.Overlay.Pending
