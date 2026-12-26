module
public import EndCases
public import ReverseExample

/-! # Boundary tests for the full common-block theorem

The witness has return t ↦ 2t, with I = [-2,2] and J = [-4,4].
Its only listed actual pair is (-1,-2). The auxiliary pair (1,2)
provides a counterexample if the marking hypothesis is dropped.
-/
@[expose] public section
namespace MISR.Walk.Marked.Double
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
  [Field X] [OrderedRing X] (c : Complete X)

theorem reversed_boundary :
    charts.U c actual 0 (-1) ∧ ¬ charts.U c actual 0 (-2) ∧
    charts.Cut c actual 0 (-1) (-2) ∧ ¬ charts.Joint c actual 0 (-1) (-2) ∧
    charts.Joint c actual 1 (-1) (-2) ∧ ¬ charts.Cut c actual 1 (-1) (-2) := by
  obtain ⟨d,e,hd,he,_⟩ := (reverse_hit c).separated (show 0 < 2 by decide)
  have u := (charts.U_moving c actual 0 (x:=-1) ⟨d,hd⟩).mpr (reverse_in c)
  have v := fun h => reverse_out c ((charts.U_moving c actual 0 (x:=-2) ⟨e,he⟩).mp h)
  obtain ⟨b,k,a,g⟩ := reverse_kept c
  have joint : charts.Joint c actual 1 (-1) (-2) := ⟨.inl b,k,a,g⟩
  exact ⟨u,v,reverse_hit c,fun j => charts.joint_uncut c actual 0 j (reverse_hit c),
    joint,charts.joint_uncut c actual 1 joint⟩

/-- The least positive mark is 2. Point 1 is in the free complement
even though its image is 2. -/
theorem free_one : (charts.layout c actual 0).Free 1 := by
  apply ((charts.candidates c actual 0).free_iff (charts.ends c)).mpr
  rintro ⟨b,i,hi,own⟩
  let C := b.part
  have a : C.grid.Own (b.cut.lo+i) 1 := (b.own i 1).mp own
  have lo : C.a ≤ 1 := ((C.union_iff c 1).mp
    ⟨_,Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) b.cut.bound,a⟩).1
  have pos : 0 < C.a := Std.not_le.mp fun h =>
    (charts.line c).not_fixed_of_moves ((C.member a) 0 (Or.inl ⟨h,by grind⟩)) (fixed c)
  have marks := C.first
  have transfer (z : X) (m : z ∈ charts.marks c actual) : z ∈ [-2,2,-4,4,-1,-2] := by
    rwa [reverse_marks] at m
  have marks := transfer C.a marks
  simp only [List.mem_cons,List.not_mem_nil,or_false] at marks
  grind

noncomputable def positivePart : Component (charts.line c) (charts.marks c actual) where
  dir := false
  a := 2
  b := 4
  first := by simp [reverse_marks]
  last := by simp [reverse_marks]
  connected := fun x h => rightward c x (by grind)
  bounds := by
    intro y h k
    have pos : 0 < y := Std.not_le.mp fun l =>
      (charts.line c).not_fixed_of_moves (k 0 (Or.inr ⟨l,by grind⟩)) (fixed c)
    simp only [reverse_marks,List.mem_cons,List.not_mem_nil,or_false] at h
    grind

theorem positive_first : (positivePart c).grid.z 1 = 4 := by
  change (T c).map false 2 = 4
  rw [forward c (by grind)]
  grind

theorem positive_count : (positivePart c).count c = 2 :=
  (charts.line c).landing false 2 4 (positivePart c).move c (positivePart c).connected
    (positivePart c).ordered (i:=1) (positive_first c)

theorem two_rejected : ¬ charts.U c actual 0 2 := by
  let b : Block (charts.line c) (charts.marks c actual) c 2 0 :=
    ⟨positivePart c,⟨0,2,by decide,by rw [positive_count]; decide,Or.inl rfl,
      Or.inr rfl,by intro i a e; omega⟩⟩
  let Q := charts.common c actual 0
  have h : Q.owns (.inl b) 2 := (charts.candidates c actual 0).begins b
  have g : Q.owns (.inl b) 4 := by
    rw [← positive_first c]
    exact ⟨1,show 1 < 2 by decide,(positivePart c).grid.endpoint 1⟩
  intro u
  have k := (Q.U_iff (D:=data.overlap key 0) h).mp u
  exact (show ¬ (4:X) ≤ 2 by grind) ((reverse_overlap _).mp (k 4 g)).2

def auxiliary : {t : X // data.cell key t} := ⟨1,cell _ (by grind)⟩

/-- Dropping the quantifier over the listed actual pairs is false, even
for a single affine return. The auxiliary pair (1,2) is deleted without
a common charge. Its first coordinate lies in a selected ordinary block. -/
theorem auxiliary_crosses :
    auxiliary (X:=X) ∉ actual ∧
    data.coordinate 0 false auxiliary.val auxiliary.property = (1 : X) ∧
    data.coordinate 0 true auxiliary.val auxiliary.property = (2 : X) ∧
    charts.U c actual 0 1 ∧ ¬ charts.U c actual 0 2 ∧
    ¬ charts.Joint c actual 0 1 2 ∧ ¬ charts.Cut c actual 0 1 2 := by
  refine ⟨?_,(data.coordinate_spec 0 false _ auxiliary.property).2,?_,?_,two_rejected c,
    fun h => two_rejected c (charts.joint_inside c actual 0 h).2,?_⟩
  · intro h
    have e := congrArg Subtype.val (List.mem_singleton.mp h)
    change (1 : X) = -1 at e
    grind
  · refine (data.coordinate_spec 0 true _ auxiliary.property).2.trans ?_
    exact Semiring.mul_one _
  · exact (charts.U_free c actual 0 (free_one c)).mpr ((reverse_overlap 1).mpr (by grind))
  · intro h
    obtain ⟨b,_,u,_,_⟩ := Charged.separated h (show 0 < 2 by decide)
    exact ((charts.candidates c actual 0).free_iff (charts.ends c)).mp (free_one c) ⟨b,u⟩

end MISR.Walk.Marked.Double
