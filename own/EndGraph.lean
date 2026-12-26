module
public import EndMap

/-! # The physical meaning of a return graph
The end slot p fixes the orientation in which the return parameter
is read. The graph contains both directions of every physical link.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] [LT X] {m i : Nat} {S : Strip X P X}

def Book.Graph (D : Book m i S) (R : ReturnMap X) (p : Bool) :=
  (∀ x, R.dom x → S.dom x ∧ S.dom (R.rho x)) ∧
  ∀ e, D.turn e ↔ ∃ x, R.dom x ∧
    (e = (S.tip p x, S.tip (!p) (R.rho x)) ∨ e = (S.tip (!p) (R.rho x), S.tip p x))

namespace Book.Graph
variable {D : Book m i S} {R : ReturnMap X} {p : Bool} (g : D.Graph R p)
include g

theorem forward {x : X} (h : R.dom x) : D.turn (S.tip p x,S.tip (!p) (R.rho x)) :=
  (g.2 _).mpr ⟨x,h,.inl rfl⟩

theorem backward {x : X} (h : R.dom x) : D.turn (S.tip (!p) (R.rho x),S.tip p x) :=
  (g.2 _).mpr ⟨x,h,.inr rfl⟩

theorem restricted {V : X → Prop} {x : X} (h : R.cut V x) :
    D.Arc V (S.tip p x,S.tip (!p) (R.rho x)) := by
  refine .inr ⟨g.forward h.1,?_⟩
  rintro z (rfl|rfl)
  · exact ⟨_,_,h.2.1,(g.1 x h.1).1,rfl⟩
  · exact ⟨_,_,h.2.2,(g.1 x h.1).2,rfl⟩

end Book.Graph
end MISR.Walk.Overlay.Cyclic

