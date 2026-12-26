module
public import Classified
public import PathLift
@[expose] public section

/-! Match a Lax cycle to its original native row list. The parameter can be
reversed. No density, nondegeneracy, or actual-link predicate is required. -/
namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153.PositionTests
open Lax610153.Returns Lax610153.Bands
open Lax610153.StripFamily (protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Layer ℝ (Set Cell) ℝ n mate}
    {C : Cycle s} {p : Slice s} {D : Set (Slice s)}
    {B : Cell} {src : Lax610153.Predecessor.Source B}
    {N : Lax610153.Subdivision.Layout B} {G : Lax610153.Children.Family src N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} {F : Lax610153.Walks.System}

structure RowChart (m i : ℕ) (L : Layer ℝ (Set Cell) ℝ n mate) (C : Cycle s) where
  slot : Fin n
  book : Book m i (L.rows slot)
  stored : book.Native L slot
  coord : Tick → ℝ
  len : (L.rows slot).d + 1 = C.len
  live : ∀ x ∈ C.base, (L.rows slot).dom (coord x)
  row : ∀ x ∈ C.base, ∀ j < C.len, (L.rows slot).entry (coord x) j = other (C.row j x)
  turn : ∀ x ∈ C.base, ∀ y ∈ C.base, time y = C.h (time x) →
    book.turn (C.row (L.rows slot).d x, other (C.row 0 y))

def Gap (F : Lax610153.Walks.System) (p : Slice s) :=
  ∃ j < p.1.len, ∀ x ∈ part p.1 p.2, ¬ together F (p.1.row j x).1

theorem exposedGap (why : Classified F D) (hp : p ∈ openedSet F D)
    {a b : Tick} (e : piece p a b) (new : ¬guard p.1 a b) : Gap F p := by
  rcases why p hp with ⟨z,hz,_,eq⟩ | gap
  · exact (new ⟨z,hz,by rw [← eq]; exact e⟩).elim
  · exact gap

theorem movedGap {M : Lax610153.StripFamily.Layer s} (div : Division M.rings F D)
    (why : Classified F D) (hp : p ∈ openedSet F D)
    {a b : Tick} (e : moved F (piece p) a b) (new : ¬moved F (protectedPairs M) a b) :
    Gap F p := by
  obtain ⟨x,y,hx,hy,edge⟩ := e
  exact exposedGap why hp edge (fun g => new ⟨x,y,hx,hy,.inr ⟨_,div.parent _ hp.1,g⟩⟩)

variable (h : Bounded G H J K R V)

theorem joinedTogether {z : Tick} (j : Joined (fromChange h).send z) :
    together (change G J R V) z.1 := by
  obtain ⟨y,a,b⟩ := j
  have l := (change_iff h _ _).mp a
  have r := (change_iff h _ _).mp b
  rcases z with ⟨u,_|_⟩
  · exact ⟨y.1,!y.2,y.2,r,l⟩
  · exact ⟨y.1,y.2,!y.2,l,r⟩

namespace RowChart
variable (A : RowChart m i L C) {W : Set ℝ} {x y : Tick}

def region (W : Set ℝ) (t : ℝ) := ∃ x ∈ part C W, A.coord x = t

theorem broken (gap : Gap (change G J R V) (C,W)) :
    Broken (fromChange h).send (L.rows A.slot) (A.region W) := by
  obtain ⟨j,hj,g⟩ := gap
  change j < C.len at hj
  rintro _ ⟨a,ha,rfl⟩ _
  have := A.len
  refine ⟨j,by omega,?_⟩
  rw [A.row a ha.1 j hj]
  exact fun e => g a ha (joinedTogether h (z:=other (C.row j a)) e)

theorem forward (a : arc C (part C W) x y) : A.book.Arc (A.region W) (x,y) := by
  obtain ⟨u,hu,j,hj,v,hv,k,hk,step,rfl,rfl⟩ := a
  have len := A.len
  rcases step with ⟨lt,same,rfl⟩ | ⟨last,eq,rfl⟩
  · subst v
    refine .inl ⟨A.coord u,⟨u,hu,rfl⟩,A.live u hu.1,j,by omega,.inl ⟨?_,?_⟩⟩
    · rw [A.row u hu.1 j hj]
      exact (twice _).symm
    · exact (A.row u hu.1 _ hk).symm
  · have ej : j = (L.rows A.slot).d := by omega
    subst j
    refine .inr ⟨A.turn u hu.1 v hv.1 eq,?_⟩
    rintro z (rfl|rfl)
    · refine ⟨A.coord u,true,⟨u,hu,rfl⟩,A.live u hu.1,?_⟩
      change flip ((L.rows A.slot).entry (A.coord u) (L.rows A.slot).d) = _
      rw [A.row u hu.1 _ hj]
      exact twice _
    · exact ⟨A.coord v,false,⟨v,hv,rfl⟩,A.live v hv.1,A.row v hv.1 0 hk⟩

theorem arcOfEdge (e : edges C (part C W) x y) : A.book.Arc (A.region W) (x,y) := by
  rcases e with a|a
  · exact A.forward a
  rcases A.forward a with ⟨t,ht,d,j,hj,⟨l,r⟩|⟨l,r⟩⟩|⟨t,endpt⟩
  · exact .inl ⟨t,ht,d,j,hj,.inr ⟨r,l⟩⟩
  · exact .inl ⟨t,ht,d,j,hj,.inl ⟨r,l⟩⟩
  · exact .inr ⟨A.book.unturn _ t,fun z hz => endpt z hz.symm⟩

def sliceWalk (F : Lax610153.Walks.System) (p : Slice s) (w : Word Tick) :=
  Switches flip w ∧ ∀ e ∈ w, moved F (piece p) e.1 e.2

theorem walk {w : Word Tick} (hw : sliceWalk (change G J R V) (C,W) w) :
    (fromChange h).walk (A.book.Arc (A.region W)) w := by
  refine ⟨hw.1,?_⟩
  intro e he
  obtain ⟨x,y,sx,sy,a⟩ := hw.2 e he
  exact ⟨(x,y),A.arcOfEdge a,(change_iff h _ _).mpr sx,(change_iff h _ _).mpr sy⟩

theorem brokenLift {w : Word Tick} (gap : Gap (change G J R V) (C,W))
    (hw : sliceWalk (change G J R V) (C,W) w) :
    hits ((fromChange h).painted A.book.F) w ≤ 1 ∧
    ∃ u, Carries (fromChange h).send u w ∧ L.offer u :=
  ⟨A.book.broken_count _ (A.broken h gap) (A.walk h hw),
   A.book.broken_lift _ A.stored (A.broken h gap) (A.walk h hw)⟩

end RowChart

/-- One newly exposed pair certifies the entire slice, even when the
particular walk being lifted does not contain that pair. -/
theorem exposedLift {M : Lax610153.StripFamily.Layer s}
    (A : RowChart m i L p.1) (div : Division M.rings (change G J R V) D)
    (why : Classified (change G J R V) D) (hp : p ∈ openedSet (change G J R V) D)
    {a b : Tick} (e : moved (change G J R V) (piece p) a b)
    (new : ¬moved (change G J R V) (protectedPairs M) a b)
    {w : Word Tick} (hw : RowChart.sliceWalk (change G J R V) p w) :
    hits ((fromChange h).painted A.book.F) w ≤ 1 ∧
    ∃ u, Carries (fromChange h).send u w ∧ L.offer u :=
  A.brokenLift h (movedGap div why hp e new) hw

end MISR.Integration.Destination
