module
public import Cases

/-! # Two endpoint steps cover the symmetric difference

For a fixed coordinate the two exact ranges agree on membership. Thus
coincident corresponding endpoints contribute nothing. For a nontrivial
endpoint step the closed segment is contained in the two consecutive
half-open cells of its marked ends, in either physical orientation.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

/-- Closed interval between the arguments, without choosing their order. -/
def EndSpan (a b x : X) := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

namespace Component
variable {T : Auto X} {M : List X}

/-- The exact middle boundary belongs to the second cell. -/
theorem two_cells (C : Component T M) {a b x : X} {i : Nat}
    (ha : C.grid.Own i a) (hb : C.grid.Own (i+1) b) (h : EndSpan a b x) :
    C.grid.Own i x ∨ C.grid.Own (i+1) x := by
  have before : a < b := Std.lt_of_lt_of_le ha.2 (Std.not_lt.mp hb.1)
  have ab := h.resolve_right (fun k => Std.not_le.mpr before (Std.le_trans k.1 k.2))
  by_cases r : x < C.grid.z (i+1)
  · exact Or.inl ⟨Std.not_lt.mpr (Std.le_trans (Std.not_lt.mp ha.1) ab.1),r⟩
  · exact Or.inr ⟨r,Std.lt_of_le_of_lt ab.2 hb.2⟩

end Component

/-- Endpoints stay geometric, including omitted ends of open ranges. -/
def Window.edge (W : Window X) (high r : Bool) :=
  if high then W.high r else W.low r

omit [Std.LawfulOrderLT X] [LT X] in
theorem Window.edge_eq [Field X] (W : Window X) (high r : Bool) :
    W.extend r (W.edge high r) = W.edge high (!r) := by
  cases high
  · exact W.low_eq r
  · exact W.high_eq r

/-- Bound a point outside the other range by one of the two corresponding
endpoint segments. The strict interior test keeps all endpoint cases. -/
theorem Window.one_side (W : Window X) (r : Bool) {x : X}
    (h : W.dom r x) (k : ¬ W.dom (!r) x) :
    ∃ high, EndSpan (W.edge high r) (W.edge high (!r)) x := by
  have a := (W.side r).bounds h
  by_cases low : W.low (!r) < x
  · have b : W.high (!r) ≤ x := Std.not_lt.mp fun u => k ((W.side (!r)).inner low u)
    exact ⟨true,Or.inr ⟨b,a.2⟩⟩
  · exact ⟨false,Or.inl ⟨a.1,Std.not_lt.mp low⟩⟩

variable [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m}
namespace Charts
variable (A : Charts H s j) (c : Complete X) (actual : List {t // H.cell s t})

theorem fixed_membership {x : X} (h : (A.line c).Fixed x) :
    H.imageAt s j false x ↔ H.imageAt s j true x := by
  have transfer (r : Bool) (a : H.imageAt s j r x) : H.imageAt s j (!r) x := by
    have b := A.conflict.rho_image r a
    rw [← A.extends_on c r a,(A.line c).map_fixed r h] at b
    exact b
  exact ⟨transfer false,transfer true⟩

theorem delta_not_fixed {x : X}
    (h : H.imageAt s j false x ∧ ¬ H.imageAt s j true x ∨
         H.imageAt s j true x ∧ ¬ H.imageAt s j false x) : ¬ (A.line c).Fixed x := by
  intro f
  have g := A.fixed_membership c f
  exact h.elim (fun a => a.2 (g.mp a.1)) (fun a => a.2 (g.mpr a.1))

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem endpoint_marked (high r : Bool) :
    (A.window c).edge high r ∈ A.marks c actual := by
  cases high
  · exact (A.ends_marked c actual r).1
  · exact (A.ends_marked c actual r).2

theorem endpoint_step (high : Bool) :
    (A.line c).map false ((A.window c).edge high false) = (A.window c).edge high true :=
  (A.window c).edge_eq high false

/-- The two geometric marks are a single forward or inverse step.
For equal endpoints we obtain a fixed point instead. -/
theorem endpoint_pair (high : Bool) :
    let a := (A.window c).edge high false
    let b := (A.window c).edge high true
    ((A.line c).Fixed a ∧ a = b) ∨
    ∃ (C : Component (A.line c) (A.marks c actual)) (i : Nat), i+1 < C.count c ∧
      ((C.dir = false ∧ C.grid.Own i a ∧ C.grid.Own (i+1) b) ∨
       (C.dir = true ∧ C.grid.Own i b ∧ C.grid.Own (i+1) a)) :=
  Component.pair c (A.endpoint_marked c actual high false)
    (A.endpoint_marked c actual high true) (A.endpoint_step c high)

theorem delta_between {x : X}
    (h : H.imageAt s j false x ∧ ¬ H.imageAt s j true x ∨
         H.imageAt s j true x ∧ ¬ H.imageAt s j false x) :
    ∃ high, EndSpan ((A.window c).edge high false) ((A.window c).edge high true) x ∧
      (A.window c).edge high false ≠ (A.window c).edge high true := by
  let W := A.window c
  have ex : ∃ high, EndSpan (W.edge high false) (W.edge high true) x := by
    rcases h with ⟨p,q⟩|⟨p,q⟩
    · exact W.one_side false p q
    · obtain ⟨high,k⟩ := W.one_side true p q
      exact ⟨high,Or.symm k⟩
  obtain ⟨high,k⟩ := ex
  refine ⟨high,k,fun e => A.delta_not_fixed c h ?_⟩
  change W.edge high false = W.edge high true at e
  rw [← e] at k
  have u := k.elim id id
  rw [Std.le_antisymm u.2 u.1]
  exact (A.endpoint_step c high).trans e.symm

/-- At most two cells for one side, and no cells needed for a zero step. -/
theorem side_cover (high : Bool) :
    let a := (A.window c).edge high false
    let b := (A.window c).edge high true
    ∃ l : List (Cell (A.line c) (A.marks c actual) c), l.length ≤ 2 ∧
      ∀ x, EndSpan a b x → a ≠ b → ∃ E ∈ l, E.owns x := by
  intro a b
  rcases A.endpoint_pair c actual high with ⟨_,eq⟩|⟨C,i,hi,u⟩
  · exact ⟨[],by simp,fun _ _ ne => False.elim (ne eq)⟩
  let e : Cell (A.line c) (A.marks c actual) c := ⟨C,⟨i,Nat.lt_of_succ_lt hi⟩⟩
  let d : Cell (A.line c) (A.marks c actual) c := ⟨C,⟨i+1,hi⟩⟩
  refine ⟨[e,d],by simp,?_⟩
  intro x span _
  have either : e.owns x ∨ d.owns x := by
    rcases u with ⟨_,l,r⟩|⟨_,l,r⟩
    · exact C.two_cells l r span
    · exact C.two_cells l r (Or.symm span)
  exact either.elim (fun a => ⟨e,List.mem_cons_self,a⟩)
    (fun b => ⟨d,List.mem_cons_of_mem _ List.mem_cons_self,b⟩)

/-- This covers *all* coordinates in the symmetric difference, including
points with no actual pair. -/
theorem delta_cover :
    ∃ l : List (Cell (A.line c) (A.marks c actual) c), l.length ≤ 4 ∧
      ∀ x, (H.imageAt s j false x ∧ ¬ H.imageAt s j true x ∨
            H.imageAt s j true x ∧ ¬ H.imageAt s j false x) → ∃ E ∈ l, E.owns x := by
  obtain ⟨left,l,hl⟩ := A.side_cover c actual false
  obtain ⟨right,r,hr⟩ := A.side_cover c actual true
  refine ⟨left ++ right,by rw [List.length_append]; omega,?_⟩
  intro x h
  obtain ⟨high,span,ne⟩ := A.delta_between c h
  cases high with
  | false =>
    obtain ⟨E,m,u⟩ := hl x span ne
    exact ⟨E,List.mem_append_left _ m,u⟩
  | true =>
    obtain ⟨E,m,u⟩ := hr x span ne
    exact ⟨E,List.mem_append_right _ m,u⟩

theorem delta_cells :
    ∃ l : List (Cell (A.line c) (A.marks c actual) c), l.Nodup ∧ l.length ≤ 4 ∧
      ∀ E, E ∈ l ↔ ∃ x, E.owns x ∧
        (H.imageAt s j false x ∧ ¬ H.imageAt s j true x ∨
         H.imageAt s j true x ∧ ¬ H.imageAt s j false x) := by
  classical
  obtain ⟨sides,bound,all⟩ := A.delta_cover c actual
  let hits := fun E : Cell (A.line c) (A.marks c actual) c => ∃ x, E.owns x ∧
    (H.imageAt s j false x ∧ ¬ H.imageAt s j true x ∨
     H.imageAt s j true x ∧ ¬ H.imageAt s j false x)
  obtain ⟨l,nd,le,mem⟩ := trim (sides.filter (fun E => decide (hits E)))
  refine ⟨l,nd,Nat.le_trans le (Nat.le_trans (List.length_filter_le ..) bound),?_⟩
  intro E
  change E ∈ l ↔ hits E
  rw [mem,List.mem_filter,decide_eq_true_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,a,b⟩ := h
  obtain ⟨d,hd,q⟩ := all x b
  exact Cell.unique q a ▸ hd

end Charts
end MISR.Walk.Marked
