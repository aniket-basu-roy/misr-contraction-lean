module
public import GapCount

/-! # Ordinary blocks, isolated endpoints and the full interior U

The selected family comprises all common blocks contained in I ∩ J.
No inclusion test uses the closed hull of a range or of a moving block.
-/
@[expose] public section
namespace MISR.Walk.Marked.Charts
open Overlay Lean.Grind
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (actual : List {t // H.cell s t}) (res : Fin m)


noncomputable def ends : List X :=
  let W := A.window c
  [W.low false,W.high false,W.low true,W.high true]

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem endpoints (r : Bool) :
    (A.window c).low r ∈ A.ends c ∧ (A.window c).high r ∈ A.ends c := by
  cases r <;> simp [ends]

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem endpoint_mark {x : X} (h : x ∈ A.ends c) : x ∈ A.marks c actual :=
  List.mem_append_left _ h

noncomputable def layout := (A.candidates c actual res).layout (A.ends c)

abbrev Common := (A.candidates c actual res).Family (A.ends c)

noncomputable def common : Partition X (A.Common c actual res) :=
  (A.candidates c actual res).mixed (A.ends c)

def Selected := (A.common c actual res).Keep (H.overlap s j)

def U := (A.common c actual res).U (H.overlap s j)

def Incomplete := (A.common c actual res).Incomplete (H.overlap s j)

theorem finite_common :
    ∃ l : List (A.Common c actual res), l.Nodup ∧ ∀ b, b ∈ l := by
  obtain ⟨l,_,all⟩ := Block.finite (A.line c) (A.marks c actual) c
    (Nat.zero_lt_of_lt res.isLt) res.isLt
  exact (A.candidates c actual res).finite_mixed (A.ends c) l all

noncomputable def blocks := Classical.choose (A.finite_common c actual res)

theorem blocks_spec :
    (A.blocks c actual res).Nodup ∧ ∀ b, b ∈ A.blocks c actual res :=
  Classical.choose_spec (A.finite_common c actual res)

theorem gap_count :
    ∃ l : List (A.layout c actual res).Gap, l.Nodup ∧
      l.length ≤ (A.marks c actual).length + 9 ∧ ∀ g, g ∈ l := by
  obtain ⟨l,nd,lim,all⟩ := A.gap_bound c actual res (A.ends c)
  exact ⟨l,nd,lim,all⟩

theorem U_subset {x : X} (h : A.U c actual res x) : H.overlap s j x :=
  (A.common c actual res).U_subset h

theorem U_convex : ConvexI (A.U c actual res) :=
  (A.common c actual res).convex_U (Pending.overlap_convex A.full s j)

theorem U_moving {x : X} (h : ∃ b, (A.candidates c actual res).carrier b x) :
    A.U c actual res x ↔ (A.candidates c actual res).interior x :=
  (A.candidates c actual res).old_part (A.ends c) h

/-- Every fixed point is free, including one absent from the input list. -/
theorem fixed_free {x : X} (fx : (A.line c).Fixed x) :
    (A.layout c actual res).Free x := by
  apply ((A.candidates c actual res).free_iff (A.ends c)).mpr
  rintro ⟨b,i,_,hx⟩
  exact b.part.fixed_out fx (b.cut.lo+i) ((b.own i x).mp hx)

/-- The converse needs marking. Arbitrary coordinates in a gap may move. -/
theorem free_mark {x : X} (hx : x ∈ A.marks c actual) :
    (A.layout c actual res).Free x ↔ (A.line c).Fixed x := by
  refine ⟨fun free => Classical.byContradiction fun nf => ?_,A.fixed_free c actual res⟩
  exact ((A.candidates c actual res).free_iff (A.ends c)).mp free
    ((A.coverage c actual res hx).mpr nf)

theorem fixed_endpoint {e : X} (he : e ∈ A.ends c) :
    (A.line c).Fixed e ↔ ∃ g : (A.layout c actual res).Gap,
      ∀ x, (A.common c actual res).owns (.inr g) x ↔ x = e := by
  let R := A.layout c actual res
  constructor
  · intro f
    obtain ⟨g,hg⟩ := R.cover (A.fixed_free c actual res f)
    exact ⟨g,R.isolated hg he⟩
  · rintro ⟨g,hg⟩
    exact (A.free_mark c actual res (A.endpoint_mark c actual he)).mp
      (R.free (g:=g) ((hg e).mpr rfl))

/-- Strict comparisons in both directions detect equality at either end.
Even a half-open or singleton range has constant membership on a gap. -/
theorem gap_range {g : (A.layout c actual res).Gap} {x y : X}
    (hx : (A.layout c actual res).Own g x) (hy : (A.layout c actual res).Own g y)
    (r : Bool) : H.imageAt s j r x ↔ H.imageAt s j r y := by
  let R := A.layout c actual res
  have h := A.endpoints c r
  exact ((A.window c).side r).same_iff (R.ends_eq hx hy h.1) (R.ends_eq hx hy h.2)

theorem gap_selected {g : (A.layout c actual res).Gap} {x : X}
    (hx : (A.layout c actual res).Own g x) :
    A.Selected c actual res (.inr g) ↔ H.overlap s j x := by
  constructor
  · exact fun h => h x hx
  · intro a y b
    exact ⟨(A.gap_range c actual res hx b false).mp a.1,
      (A.gap_range c actual res hx b true).mp a.2⟩

theorem U_free {x : X} (h : (A.layout c actual res).Free x) :
    A.U c actual res x ↔ H.overlap s j x := by
  obtain ⟨g,hg⟩ := (A.layout c actual res).cover h
  exact ((A.common c actual res).U_iff (D:=H.overlap s j) (b:=.inr g) hg).trans
    (A.gap_selected c actual res hg)

theorem U_fixed {x : X} (fx : (A.line c).Fixed x) :
    A.U c actual res x ↔ H.overlap s j x :=
  A.U_free c actual res (A.fixed_free c actual res fx)

/-- Preserve the previous selector on every moving block. -/
theorem U_iff (x : X) :
    A.U c actual res x ↔ (A.candidates c actual res).interior x ∨
      ((A.layout c actual res).Free x ∧ H.overlap s j x) := by
  constructor
  · rintro ⟨b,k,h⟩
    cases b with
    | inl b => exact Or.inl ⟨b,k,h⟩
    | inr g => exact Or.inr ⟨(A.layout c actual res).free (g:=g) h,k _ h⟩
  · rintro (⟨b,k,h⟩|⟨f,d⟩)
    · exact ⟨.inl b,k,h⟩
    · exact (A.U_free c actual res f).mpr d

theorem incomplete_moving {b : A.Common c actual res} (h : A.Incomplete c actual res b) :
    ∃ d, b = .inl d := by
  cases b with
  | inl d => exact ⟨d,rfl⟩
  | inr g =>
    obtain ⟨⟨x,a,l⟩,n⟩ := h
    exact False.elim (n ((A.gap_selected c actual res (g:=g) a).mpr l))

theorem incomplete_two {a b d : A.Common c actual res}
    (i : A.Incomplete c actual res a) (j' : A.Incomplete c actual res b)
    (k : A.Incomplete c actual res d) : a = b ∨ b = d ∨ a = d :=
  (A.common c actual res).at_most_two (Pending.overlap_convex A.full s j) i j' k

/-- The overlap outside U is covered by incomplete moving blocks only. -/
theorem outside {x : X} (h : H.overlap s j x) (out : ¬ A.U c actual res x) :
    ∃ b, A.Incomplete c actual res (.inl b) ∧ (A.candidates c actual res).carrier b x ∧
      (A.candidates c actual res).width b ≤ m := by
  obtain ⟨d,hd⟩ := (A.common c actual res).cover x
  have bad := ((A.common c actual res).outside_iff hd h).mp out
  obtain ⟨b,rfl⟩ := A.incomplete_moving c actual res bad
  exact ⟨b,bad,hd,A.size c actual res b⟩

end MISR.Walk.Marked.Charts
