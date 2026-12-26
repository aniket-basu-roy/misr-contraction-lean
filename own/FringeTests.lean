module
public import Retained
public import SharpStep

/-! # A retained interval with arbitrarily many auxiliary pairs

For I = (0,2], J = (1,3], rho(x) = x+1 and cut residue 1 modulo 2,
the incomplete block [1,3) contains the two cells [1,2) and [2,3).
The sole actual source t can be anywhere in [1,2). At t = 1 the
refined restriction is a singleton. At 1 < t < 2 it contains every
pair (x,x+1) for 1 < x < 2, including all unlisted auxiliary pairs.
-/
@[expose] public section
namespace MISR.Walk.Marked.Sharp
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] (c : Complete X)
    (t : X) (h : 1 ≤ t ∧ t < 2)

def sample : {u : X // data.cell Double.key u} :=
  ⟨t,cell ⟨Std.lt_of_lt_of_le (by grind) h.1,Std.le_of_lt h.2⟩⟩

def input := [sample t h]

theorem sample_coords :
    data.coordinate 0 false (sample t h).val (sample t h).property = t ∧
    data.coordinate 0 true (sample t h).val (sample t h).property = t+1 := by
  rw [coord,coord]
  exact ⟨Semiring.add_zero _,rfl⟩

theorem ends : charts.ends c = [0,2,1,3] := by
  unfold Charts.ends
  simp only [(limits c false).1,(limits c false).2,(limits c true).1,(limits c true).2]
  simp [shift] <;> grind

theorem input_marks : charts.marks c (input t h) = [0,2,1,3,t,t+1] := by
  change charts.ends c ++ [data.coordinate 0 false (sample t h).val (sample t h).property,
    data.coordinate 0 true (sample t h).val (sample t h).property] = _
  rw [ends,(sample_coords t h).1,(sample_coords t h).2]
  rfl

noncomputable def testPart :
    Component (charts.line c) (charts.marks c (input t h)) where
  dir := false
  a := 0
  b := 3
  first := by simp [input_marks]
  last := by simp [input_marks]
  connected := (part c).connected
  bounds := by
    intro y m _
    simp only [input_marks,List.mem_cons,List.not_mem_nil,or_false] at m
    grind

noncomputable def middle :
    charts.Moving c (input t h) 1 where
  part := testPart c t h
  cut := {
    lo := 1
    width := 2
    positive := by decide
    bound := by
      change 1+2 ≤ (part c).count c
      rw [count]; decide
    left := Or.inr rfl
    right := Or.inr rfl
    intact := by intro i a b; change i%2 ≠ 1; omega }

theorem spans (x y : X) :
    (middle c t h).Straddles 0 x y ↔ (1 ≤ x ∧ x < 2) ∧ (2 ≤ y ∧ y < 3) := by
  change (¬ x < (part c).grid.z 1 ∧ x < (part c).grid.z 2) ∧
    (¬ y < (part c).grid.z 2 ∧ y < (part c).grid.z 3) ↔ _
  rw [(orbit c).2.1,(orbit c).2.2.1,(orbit c).2.2.2.1,Std.not_lt,Std.not_lt]

theorem incomplete : charts.Incomplete c (input t h) 1 (.inl (middle c t h)) := by
  have bx := (spans c t h 1 2).mpr (by grind)
  let Q := charts.common c (input t h) 1
  have a : Q.owns (.inl (middle c t h)) 1 := ⟨0,show 0 < 2 by decide,bx.1⟩
  have b : Q.owns (.inl (middle c t h)) 2 := ⟨1,show 1 < 2 by decide,bx.2⟩
  have d : data.overlap Double.key 0 (2:X) := by
    simp only [Pending.overlap,range,shift,Bool.false_eq_true,ite_true,ite_false]
    grind
  have e : ¬ data.overlap Double.key 0 (1:X) := by
    simp only [Pending.overlap,range,shift,Bool.false_eq_true,ite_true,ite_false]
    grind
  exact ⟨⟨2,b,d⟩,fun k => e (k _ a)⟩

noncomputable def label : charts.Key c (input t h) 1 :=
  ((middle c t h,0),charts.rank c t)

theorem slice_at : charts.Slice c (input t h) 1 (label c t h) t (t+1) := by
  have r : data.imageAt Double.key 0 false t := (range false t).mpr (by simp [shift]; grind)
  exact ⟨⟨⟨incomplete c t h,show 1 < 2 by decide⟩,⟨r,forward c _⟩,
    (spans c t h _ _).mpr ⟨h,by grind⟩⟩,rfl⟩

theorem listed : label c t h ∈ charts.restrictions c (input t h) 1 := by
  apply ((charts.restrictions_spec c (input t h) 1).2.2 _).mpr
  refine ⟨sample t h,List.mem_cons_self,?_⟩
  rw [(sample_coords t h).1,(sample_coords t h).2]
  exact slice_at c t h

theorem exact_slice (x y : X) :
    charts.Slice c (input t h) 1 (label c t h) x y ↔
      1 ≤ x ∧ x < 2 ∧ y = x+1 ∧ (x = 1 ↔ t = 1) := by
  rw [charts.slice_eq c _ _ (slice_at c t h) x y]
  constructor
  · rintro ⟨⟨_,eq⟩,a,k⟩
    have g := (spans c t h x y).mp a
    rw [forward] at eq
    have w := (k 1 (by rw [ends]; simp)).1.2
    exact ⟨g.1.1,g.1.2,eq.symm,by grind⟩
  · rintro ⟨l,r,rfl,eq⟩
    have p : data.imageAt Double.key 0 false x := (range false x).mpr (by simp [shift]; grind)
    refine ⟨⟨p,forward c _⟩,(spans c t h _ _).mpr ⟨⟨l,r⟩,by grind⟩,?_⟩
    intro e he
    rw [ends] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    unfold Sides
    grind

end MISR.Walk.Marked.Sharp
