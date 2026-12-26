module
public import EndGraph

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

/-! Disjoint residual intervals after taking a convex subset out of V.
If the subset is empty, the false slot receives the entire interval. -/
namespace EndSplit
variable [LE X] {V D : X → Prop}

def afterSome (D : X → Prop) (x : X) := ∃ y, D y ∧ y ≤ x

def gap (V D : X → Prop) (b : Bool) (x : X) :=
  V x ∧ ¬ D x ∧ (afterSome D x ↔ b = true)

theorem gap_unique {b c : Bool} {x : X} (h : gap V D b x) (g : gap V D c x) :
    b = c := by
  have eq := h.2.2.symm.trans g.2.2
  cases b <;> cases c <;> simp_all

theorem gap_cover {x : X} (v : V x) (n : ¬ D x) : ∃ b, gap V D b x := by
  by_cases y : afterSome D x
  · exact ⟨true,v,n,iff_of_true y rfl⟩
  · exact ⟨false,v,n,iff_of_false y Bool.false_ne_true⟩

variable [Std.IsLinearOrder X]

theorem gap_convex (hv : ConvexI V) (hd : ConvexI D) (b : Bool) : ConvexI (gap V D b) := by
  intro x y z l r xy yz
  refine ⟨hv l.1 r.1 xy yz,?_,?_⟩
  · intro h
    obtain ⟨u,g,le⟩ := l.2.2.mpr (r.2.2.mp ⟨y,h,yz⟩)
    exact l.2.1 (hd g h le xy)
  · constructor
    · rintro ⟨u,g,h⟩
      exact r.2.2.mp ⟨u,g,Std.le_trans h yz⟩
    · intro e
      obtain ⟨u,g,h⟩ := l.2.2.mpr e
      exact ⟨u,g,Std.le_trans h xy⟩

/-- The two ends of the same path cannot be identified here.
The addresses refer to the two distinct paths before the splice. -/
abbrev Code := Option (Bool × Bool)

def address (i : Fin 5) : Code :=
  match i.val with
  | 0 => none
  | 1 => some (false,false)
  | 2 => some (false,true)
  | 3 => some (true,false)
  | _ => some (true,true)

def number : Code → Fin 5
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

theorem address_number (a : Code) : address (number a) = a := by
  rcases a with _|⟨r,b⟩
  · rfl
  · cases r <;> cases b <;> rfl

theorem number_address : ∀ i, number (address i) = i := by decide +kernel

theorem address_inj {i j : Fin 5} (e : address i = address j) : i = j :=
  (number_address i).symm.trans ((congrArg number e).trans (number_address j))

end EndSplit

namespace ReturnMap
variable [LE X] (R : ReturnMap X) (V : X → Prop)

/-- The image is taken *after* clipping the domain and target. -/
def atEnd (r : Bool) (x : X) := if r then ∃ y, R.cut V y ∧ R.rho y = x else R.cut V x

def coord (r : Bool) (x : X) := if r then R.rho x else x

theorem atEnd_iff (r : Bool) (x : X) :
    R.atEnd V r x ↔ ∃ t, R.cut V t ∧ R.coord r t = x := by
  cases r
  · simp [atEnd,coord]
  · exact Iff.rfl

theorem coord_mem {t : X} (h : R.cut V t) (r : Bool) : R.atEnd V r (R.coord r t) :=
  (R.atEnd_iff V r _).mpr ⟨t,h,rfl⟩

theorem coord_in {t : X} (h : R.cut V t) (r : Bool) : V (R.coord r t) := by
  cases r
  · exact h.2.1
  · exact h.2.2

theorem coord_inj {x y : X} (h : R.cut V x) (g : R.cut V y) (r : Bool)
    (e : R.coord r x = R.coord r y) : x = y := by
  cases r
  · exact e
  · exact R.cut_inj h g e

theorem atEnd_convex [Std.IsLinearOrder X] (h : ConvexI V) (r : Bool) :
    ConvexI (R.atEnd V r) := by
  cases r
  · exact R.cut_convex h
  · exact R.cut_image h

theorem singleton_end (a : X) (one : ∀ t, R.cut V t ↔ t = a) (r : Bool) (x : X) :
    R.atEnd V r x ↔ x = R.coord r a := by
  rw [R.atEnd_iff]
  simp [one,eq_comm]

end ReturnMap

end MISR.Walk.Overlay.Cyclic

