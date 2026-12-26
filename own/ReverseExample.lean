module
public import RunTests
public import CommonCut
public import Carrier

/-! # A reversed return exactly on a cut

The actual parameter -1 gives a return -1 ↦ -2. In the chosen witness
coordinate the inverse moves right, from -2 to -1. Cut residue 0
separates them with precisely one coordinate inside. Residue 1 keeps
both coordinates in the same selected block.
-/
@[expose] public section
namespace MISR.Walk.Marked.Double
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
  [Field X] [OrderedRing X]

def reversePair : {t : X // data.cell key t} := ⟨-1,cell _ (by grind)⟩

def actual : List {t : X // data.cell key t} := [reversePair]

theorem reverse_coords :
    data.coordinate 0 false reversePair.val reversePair.property = (-1 : X) ∧
    data.coordinate 0 true reversePair.val reversePair.property = (-2 : X) := by
  refine ⟨(data.coordinate_spec 0 false _ reversePair.property).2,?_⟩
  refine (data.coordinate_spec 0 true _ reversePair.property).2.trans ?_
  change 2 * (-1 : X) = -2
  grind

theorem reverse_range (r : Bool) (x : X) :
    data.imageAt key 0 r x ↔ level r (-2) ≤ x ∧ x ≤ level r 2 := by
  constructor
  · rintro ⟨t,h,rfl⟩
    have d : -2 ≤ t ∧ t ≤ 2 := h.1
    have a : data.coordinate 0 r t h = level r t := (data.coordinate_spec 0 r t h).2
    rw [a]
    cases r <;> simp [level] <;> grind
  · rintro ⟨h,k⟩
    have leg (t : X) (d : -2 ≤ t ∧ t ≤ 2) : data.imageAt key 0 r (level r t) :=
      ⟨t,cell t d,(data.coordinate_spec 0 r _ (cell t d)).2⟩
    exact data.imageAt_convex full key 0 r (leg _ (by grind)) (leg _ (by grind)) h k

theorem reverse_overlap (x : X) : data.overlap key 0 x ↔ -2 ≤ x ∧ x ≤ 2 := by
  rw [Pending.overlap,reverse_range,reverse_range]
  simp only [level,ite_true,Bool.false_eq_true,ite_false]
  grind

variable (c : Complete X)

theorem reverse_limits (r : Bool) :
    (charts.window c).low r = level r (-2) ∧ (charts.window c).high r = level r 2 := by
  let W := charts.window c
  let E := W.side r
  have span : level r (-2 : X) ≤ level r 2 := by
    cases r <;> simp [level] <;> grind
  have range (x : X) : W.dom r x ↔ level r (-2) ≤ x ∧ x ≤ level r 2 :=
    reverse_range r x
  exact ⟨Std.le_antisymm (E.bounds ((range _).mpr ⟨Std.le_refl _,span⟩)).1
    ((E.bot _).mpr (fun _ h => ((range _).mp h).1)),
    Std.le_antisymm ((E.top _).mpr (fun _ h => ((range _).mp h).2))
      (E.bounds ((range _).mpr ⟨span,Std.le_refl _⟩)).2⟩

theorem reverse_marks : charts.marks c actual = [-2,2,-4,4,-1,-2] := by
  change [(charts.window c).low false,(charts.window c).high false,
    (charts.window c).low true,(charts.window c).high true,
    data.coordinate 0 false reversePair.val reversePair.property,
    data.coordinate 0 true reversePair.val reversePair.property] = _
  rw [(reverse_limits c false).1,(reverse_limits c false).2,
    (reverse_limits c true).1,(reverse_limits c true).2,
    (reverse_coords (X:=X)).1,(reverse_coords (X:=X)).2]
  simp [level] <;> grind

noncomputable def reversePart : Component (charts.line c) (charts.marks c actual) where
  dir := true
  a := -4
  b := -1
  first := by simp [reverse_marks]
  last := by simp [reverse_marks]
  connected := leftward c
  bounds := by
    intro y h k
    have n : ¬ 0 ≤ y := fun l => (T c).not_fixed_of_moves
      (k 0 (Or.inl ⟨by grind,l⟩)) (fixed c)
    simp only [reverse_marks,List.mem_cons,List.not_mem_nil,or_false] at h
    grind

theorem reverse_count : (reversePart c).count c = 3 := (three_each c).2

theorem reverse_first : (reversePart c).grid.z 1 = -2 := by
  have a := backward c (x:=-4) (by grind)
  change (T c).map true (-4) = -2
  grind

theorem reverse_second : (reversePart c).grid.z 2 = -1 := landing_neg c

theorem reverse_hit :
    Charged (charts.line c) (charts.marks c actual) c 2 0 (-1) (-2) := by
  refine ⟨reversePart c,1,by rw [reverse_count]; decide,rfl,Or.inr ⟨?_,?_⟩⟩
  · rw [← reverse_first c]
    exact (reversePart c).grid.endpoint 1
  · rw [← reverse_second c]
    exact (reversePart c).grid.endpoint 2

/-- The last chunk starts at 2 for residue 0, at 1 for residue 1. -/
noncomputable def reverseTail (r : Fin 2) :
    Block (charts.line c) (charts.marks c actual) c 2 r.val where
  part := reversePart c
  cut := {
    lo := 2 - r.val
    width := r.val + 1
    positive := Nat.succ_pos _
    bound := by rw [reverse_count]; omega
    left := Or.inr (by omega)
    right := Or.inl (by rw [reverse_count]; omega)
    intact := by intro i a b; omega }

theorem reverse_tail_kept (r : Fin 2) :
    (charts.candidates c actual r).keep (reverseTail c r) := by
  intro x hx
  have h := ((charts.candidates c actual r).extent _ x).mp hx
  change (reversePart c).grid.z (2-r.val+0) ≤ x ∧
    x < (reversePart c).grid.z (2-r.val+(r.val+1)) at h
  have high : (reversePart c).grid.z 3 < 0 := (reversed_last c).2.2.2
  have a : 2-r.val+0 = 1 ∨ 2-r.val+0 = 2 := by omega
  rw [show 2-r.val+(r.val+1) = 3 by omega] at h
  apply (reverse_overlap x).mpr
  rcases a with l|l
  · rw [l,reverse_first] at h
    grind
  · rw [l,reverse_second] at h
    grind

theorem reverse_in : (charts.candidates c actual 0).interior (-1) := by
  refine ⟨reverseTail c 0,reverse_tail_kept c 0,?_⟩
  rw [← reverse_second c]
  exact (charts.candidates c actual 0).begins (reverseTail c 0)

/-- The other coordinate sits at the overlap endpoint. Its owner is the
whole block [-4,-1), which also contains -4 outside the overlap. -/
theorem reverse_out : ¬ (charts.candidates c actual 0).interior (-2) := by
  let B : Block (charts.line c) (charts.marks c actual) c 2 0 :=
    ⟨reversePart c,⟨0,2,by decide,by rw [reverse_count]; decide,
      Or.inl rfl,Or.inr rfl,by intro i a b; omega⟩⟩
  let C := charts.candidates c actual 0
  have own : C.carrier B (-2) := by
    rw [← reverse_first c]
    exact ⟨1,show 1 < 2 by decide,(reversePart c).grid.endpoint 1⟩
  rintro ⟨D,keep,hd⟩
  have e : D = B := C.carrier_unique hd own
  subst D
  have bad : data.overlap key 0 (-4 : X) := keep _ (C.begins B)
  exact (show ¬ (-2 : X) ≤ -4 by grind) ((reverse_overlap _).mp bad).1

theorem reverse_kept :
    ∃ b, (charts.candidates c actual 1).keep b ∧
      (charts.candidates c actual 1).carrier b (-1) ∧
      (charts.candidates c actual 1).carrier b (-2) := by
  refine ⟨reverseTail c 1,reverse_tail_kept c 1,?_,?_⟩
  · rw [← reverse_second c]
    exact ⟨1,show 1 < 2 by decide,(reversePart c).grid.endpoint 2⟩
  · rw [← reverse_first c]
    exact (charts.candidates c actual 1).begins (reverseTail c 1)

end MISR.Walk.Marked.Double
