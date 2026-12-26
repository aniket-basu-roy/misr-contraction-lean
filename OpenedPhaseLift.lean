module
public import OpenedRows
@[expose] public section

/-! Native staggered permissions, evaluated on the destination scan.
No target-word test here mentions an old offer or an old lift. -/
namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run zone_iff)

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Layer ℝ (Set Cell) ℝ n mate}
    {C : Cycle s} {p : Slice s} {D : Set (Slice s)}
    {B : Cell} {src : Lax610153.Predecessor.Source B}
    {N : Lax610153.Subdivision.Layout B} {G : Lax610153.Children.Family src N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges}

namespace RowChart
variable (A : RowChart m i L C) (T : Transfer (Set Cell) ℝ)
    (h : Bounded G H J K R V) {w : Word Tick} {W : Set ℝ}

/-- The last boundary is included. A reversal does not change the labels. -/
def residue (Q : Run A.book.system) :=
  ∃ k, k < (A.book.system.family Q.b).size ∧
    (A.book.system.family Q.b).atIdx k = i ∧ k ≠ A.book.system.omitted Q.b ∧
    ∀ j, Q.lo < j → j ≤ Q.hi → j % (A.book.system.family Q.b).size ≠ k

theorem residue_iff (Q : Run A.book.system) : A.residue Q ↔ Q.permits i := by
  unfold residue Run.permits
  simp only [zone_iff Q.order]

/-- Links on opposite sides of a staggered cut may be taken separately.
For repeated returns, scan the actually split directed list. -/
def permitted (w : Word Tick) :=
  hits (T.painted A.book.F) w ≤ 1 ∨
  ∃ Q : Run A.book.system, A.residue Q ∧ Scanned T Q.path w

theorem permitted_one (e : Tick × Tick) : A.permitted T [e] := by
  left
  simp only [hits]
  split <;> decide

theorem permittedLift (hw : A.permitted T w) {U : ℝ → Prop}
    (graph : T.walk (A.book.Arc U) w) :
    ∃ u, Carries T.send u w ∧ L.offer u := by
  rcases hw with short | ⟨Q,labels,scan⟩
  · exact A.book.short_lift T A.stored graph short
  · exact A.book.along_lift T A.stored Q ((A.residue_iff Q).mp labels)
      ((scanned_iff T _ _).mp scan)

/-- Conversely, an old legal word with surviving links and switches passes
the destination test, even if it runs backwards or ends at a cut. -/
theorem permittedOfLegal {u : Word Tick} (sw : Switches flip w)
    (carry : Carries T.send u w) (ok : A.book.legal u) : A.permitted T w := by
  rcases ok.2.2 with short | ⟨Q,perm,sub⟩
  · exact .inl (by rw [← carry.hits_eq (T.paint _)]; exact short)
  · exact .inr ⟨Q,(A.residue_iff Q).mpr perm,
      (scanned_iff T _ _).mpr (along_of_factor sw sub carry)⟩

theorem permitted_iff {ARegion : ℝ → Prop} (graph : T.walk (A.book.Arc ARegion) w) :
    A.permitted T w ↔ ∃ u, Carries T.send u w ∧ A.book.legal u := by
  constructor
  · intro hw
    obtain ⟨u,c,sw,arcs,_⟩ := T.invert graph
    refine ⟨u,c,sw,fun e he => A.book.forget (arcs e he),?_⟩
    rcases hw with short | ⟨Q,labels,scan⟩
    · exact .inl (by rw [c.hits_eq (T.paint A.book.F)]; exact short)
    obtain ⟨v,sub,d⟩ := ((scanned_iff T _ _).mp scan).factor
    rw [c.unique T.inj d]
    exact .inr ⟨Q,(A.residue_iff Q).mp labels,sub⟩
  · rintro ⟨u,c,ok⟩
    exact A.permittedOfLegal T graph.1 c ok

/-- A local chart of directed edges in a moving block. The cursor is the
remaining suffix at one edge. Only adjacent edges are compared. -/
structure Cursors (P : Lax610153.Walks.System) where
  rest : (Tick × Tick) → Word Tick
  locate : ∀ e : Tick × Tick, P e.1 e.2 →
    ∃ Q : Run A.book.system, A.residue Q ∧ ∃ pre, Q.path = pre ++ rest e
  step : ∀ e : Tick × Tick, P e.1 e.2 → ∃ tail, rest e = e :: tail ∧
    ∀ f : Tick × Tick, P f.1 f.2 → flip e.2 = f.1 → rest f = tail

namespace Cursors
variable {A} {P : Lax610153.Walks.System} (c : A.Cursors P)

theorem follow {e : Tick × Tick} {v : Word Tick}
    (sw : Switches flip (e :: v)) (edges : ∀ f ∈ e :: v, P f.1 f.2) :
    ∃ tail, c.rest e = (e :: v) ++ tail := by
  induction v generalizing e with
  | nil =>
    obtain ⟨tail,eq,_⟩ := c.step e (edges e (by simp))
    exact ⟨tail,eq⟩
  | cons f v ih =>
    obtain ⟨tail,eq,next⟩ := c.step e (edges e (by simp))
    obtain ⟨t,et⟩ := ih (e:=f) sw.2 (fun g hg => edges g (List.mem_cons_of_mem _ hg))
    exact ⟨t,by rw [eq,← next f (edges f (by simp)) sw.1,et]; rfl⟩

include c in
theorem test {u : Word Tick} (sw : Switches flip w) (carry : Carries T.send u w)
    (edges : ∀ e ∈ u, P e.1 e.2) : A.permitted T w := by
  have us := carry.switches T.noMerge sw
  cases u with
  | nil =>
    have eq : w = [] := List.length_eq_zero_iff.mp carry.length_eq.symm
    subst w
    exact .inl (by simp [hits])
  | cons e v =>
    obtain ⟨Q,hq,pre,eq⟩ := c.locate e (edges e (by simp))
    obtain ⟨tail,rest⟩ := c.follow us edges
    rw [rest] at eq
    exact .inr ⟨Q,hq,(scanned_iff T _ _).mpr (along_of_factor sw ⟨pre,tail,eq⟩ carry)⟩

end Cursors

/-- This is an optional alignment of the source clocks, independent of
any panel transfer or any target word. -/
def Aligned :=
  ∀ z ∈ time '' C.base, C.h z ≠ z →
    Nonempty (A.Cursors (piece (C,block C.h C.num s C.shift z)))

theorem allPermitted (align : A.Aligned) (why : Classified (change G J R V) D)
    (hp : (C,W) ∈ openedSet (change G J R V) D)
    (hw : sliceWalk (change G J R V) (C,W) w) :
    A.permitted (fromChange h) w := by
  rcases why _ hp with ⟨z,hz,moves,eq⟩ | gap
  · change W = block C.h C.num s C.shift z at eq
    subst W
    obtain ⟨c⟩ := align z hz moves
    have graph : (fromChange h).walk
        (fun e => piece (C,block C.h C.num s C.shift z) e.1 e.2) w := by
      refine ⟨hw.1,?_⟩
      intro e he
      obtain ⟨x,y,sx,sy,a⟩ := hw.2 e he
      exact ⟨(x,y),a,(change_iff h _ _).mpr sx,(change_iff h _ _).mpr sy⟩
    obtain ⟨u,carry,_,edges,_⟩ := (fromChange h).invert graph
    exact c.test _ hw.1 carry edges
  · exact .inl (A.brokenLift h gap hw).1

end RowChart
end MISR.Integration.Destination
