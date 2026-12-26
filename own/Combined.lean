module
public import Carrier
public import Whole
public import Complement

/-! # Completing a grid family to a partition of the extended line

The original moving block indices embed via Sum.inl with exactly their
old carriers and keep predicates. Sum.inr contains only occupied gaps.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Candidates
open Marked
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {D P Y K : Type} [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer X P Y N mate}
    {H : Pending D m L} {s : Signature m N} {j : Fin m}
    (C : Candidates K H s j) (E : List X)

def layout : Layout X K where
  left b := (C.grid b).z 0
  right b := (C.grid b).z (C.width b)
  ends := E

abbrev Family := K ⊕ (C.layout E).Gap

theorem positive_extent (b : K) : (C.layout E).left b < (C.layout E).right b :=
  ((C.extent b _).mp (C.begins b)).2

theorem free_iff {x : X} : (C.layout E).Free x ↔ ¬ ∃ b, C.carrier b x :=
  ⟨fun h ⟨b,u⟩ => h b ((C.extent b x).mp u),
   fun n b u => n ⟨b,(C.extent b x).mpr u⟩⟩

theorem exclusive {b : K} {g : (C.layout E).Gap} {x : X}
    (a : C.carrier b x) (h : (C.layout E).Own g x) : False :=
  (C.free_iff E).mp ((C.layout E).free h) ⟨b,a⟩

def mixed : Partition X (C.Family E) where
  owns := Sum.elim C.carrier (C.layout E).Own
  point := by
    rintro (b|g)
    · exact ⟨_,C.begins b⟩
    · exact (C.layout E).point g
  cover x := by
    by_cases h : ∃ b, C.carrier b x
    · obtain ⟨b,a⟩ := h
      exact ⟨.inl b,a⟩
    · obtain ⟨g,a⟩ := (C.layout E).cover ((C.free_iff E).mpr h)
      exact ⟨.inr g,a⟩
  unique := by
    rintro (b|g) (d|t) x a h
    · exact congrArg Sum.inl (C.carrier_unique a h)
    · exact False.elim (C.exclusive E a h)
    · exact False.elim (C.exclusive E h a)
    · exact congrArg Sum.inr ((C.layout E).unique a h)
  convex := by
    rintro (b|g)
    · exact C.carrier_convex b
    · exact (C.layout E).convex g

theorem old_keep (b : K) :
    (C.mixed E).Keep (H.overlap s j) (.inl b) ↔ C.keep b := Iff.rfl

theorem old_part {x : X} (h : ∃ b, C.carrier b x) :
    (C.mixed E).U (H.overlap s j) x ↔ C.interior x := by
  obtain ⟨b,hb⟩ := h
  rw [(C.mixed E).U_iff (b:=.inl b) hb,C.old_keep]
  constructor
  · exact fun k => ⟨b,k,hb⟩
  · rintro ⟨d,k,hd⟩
    exact C.carrier_unique hd hb ▸ k

/-- Exact gap maximality. Each convex free interval avoiding the four ends
is contained in a single gap when nonempty. -/
theorem gap_maximal {V : X → Prop} (v : ConvexI V) (point : ∃ x, V x)
    (free : ∀ x, V x → ¬ ∃ b, C.carrier b x) (avoid : ∀ x, V x → x ∉ E) :
    ∃ g : (C.layout E).Gap, ∀ x, V x → (C.layout E).Own g x := by
  have f : ∀ x, V x → (C.layout E).Free x :=
    fun x h => (C.free_iff E).mpr (free x h)
  obtain ⟨x,hx⟩ := point
  obtain ⟨g,hg⟩ := (C.layout E).cover (f _ hx)
  exact ⟨g,(C.layout E).maximal (C.positive_extent E) v f avoid hg hx⟩

theorem finite_mixed (l : List K) (hl : ∀ b, b ∈ l) :
    ∃ s : List (C.Family E), s.Nodup ∧ ∀ b, b ∈ s := by
  obtain ⟨g,_,hg⟩ := (C.layout E).finite l hl
  let all : List (C.Family E) := l.map Sum.inl ++ g.map Sum.inr
  obtain ⟨s,nd,_,mem⟩ := trim all
  refine ⟨s,nd,fun b => (mem b).mpr ?_⟩
  cases b with
  | inl b => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b,hl b,rfl⟩))
  | inr d => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨d,hg d,rfl⟩))

end MISR.Walk.Overlay.Candidates

