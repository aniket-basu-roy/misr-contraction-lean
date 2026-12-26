module
public import ReturnTests

/-! # The order properties used for the marked orbit construction -/
@[expose] public section
namespace MISR.Walk.Marked

/-- Dedekind completeness. No continuity or dynamical assumption. -/
def Complete (X : Type) [LE X] : Prop :=
  ∀ A : X → Prop, (∃ x, A x) → (∃ b, ∀ x, A x → x ≤ b) →
    ∃ c, (∀ x, A x → x ≤ c) ∧ (∀ b, (∀ x, A x → x ≤ b) → c ≤ b)

structure Auto (X : Type) [LT X] where
  map : Bool → X → X
  mono : ∀ r x y, map r x < map r y ↔ x < y
  inv : ∀ r x, map (!r) (map r x) = x

variable {X : Type} [LT X] [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

namespace Auto
variable (T : Auto X)

/-- A sign cell is the order component of a point in the moving set. -/
def Moves (r : Bool) (x : X) : Prop := x < T.map r x

def Together (r : Bool) (a b : X) : Prop :=
  ∀ x, ((a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) → T.Moves r x

def Fixed (x : X) : Prop := T.map false x = x

theorem le (r : Bool) (x y : X) : T.map r x ≤ T.map r y ↔ x ≤ y := by
  simp only [← Std.not_lt, T.mono]

end Auto
end MISR.Walk.Marked
