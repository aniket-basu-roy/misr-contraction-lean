module
public import DecisionTests

@[expose] public section
namespace MISR.Walk.Overlay.Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

/-- Data derived from the marked family below. -/
structure Round (B : Plan J X m L) where
  D : DecisionData B
  π : List B.Atom
  active : List (Label J m N)
  nd : active.Nodup
  mem : ∀ a, a ∈ active ↔ a.2 ∈ (B.pending a.1).atoms
  full : ∀ i, (B.pending i).FullLegs
  omitIndex : Label J m N → Fin m
  convex : ∀ a r, ConvexI ((B.batch a).reserve r)
  closes : ∀ a k, (B.pending a.1).InternalAt a.2 k →
    ∀ r t, (B.batch a).reserve r t →
    ∃ y, (B.batch a).reserve (!r) y ∧
       (L k.val).Across ((B.pending a.1).pair.tip r t) ((B.pending a.1).pair.tip (!r) y)
  shorter : ∀ a k, ¬ (B.pending a.1).InternalAt a.2 k →
    ∀ r t, (B.batch a).reserve r t → ∀ z,
      (L k.val).Across ((B.pending a.1).pair.tip r t) z → mate z ≠ none
  omitted : ∀ a r t, (B.batch a).reserve r t →
     (B.pending a.1).InternalAt a.2 (omitIndex a) ∧
       (B.pending a.1).best t r (omitIndex a) ∧
       ∀ j, (B.pending a.1).best t r j → omitIndex a ≤ j

abbrev Work (B : Plan J X m L) := Sum (Label J m N) B.Key
def Work.parent : B.Work → Label J m N
  | .inl a => a
  | .inr q => q.1.parent

namespace Round
variable (R : Round B)

def Both (a : Label J m N) (t : X) := ∀ r, (B.batch a).reserve r t

variable [Std.IsLinearOrder X]

def Resolved (a : Label J m N) (t : X) :=
  Both (B:=B) a t ∨ ∃ q : B.Key, q.1.parent = a ∧ R.D.cell q t ∧ R.D.Accept R.π q

def Adds (z w : Copy P X) :=
  ∃ a t r, R.Resolved a t ∧ (B.pending a.1).pair.tip r t = z ∧
    (B.pending a.1).pair.tip (!r) t = w

end Round
end MISR.Walk.Overlay.Plan
