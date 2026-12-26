module
public import ResTable
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Predecessor Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone)
open Birth (Change Stamps CarriesEdge)
variable {s m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {A C : Cycle s} {T U : Change} {F : Lax610153.Walks.System}
    {X W : Set ℝ} {fs : List Change} {x y : Tick} {e f : Tick × Tick}
    {u v w : Word Tick}
variable {B : Cell} {src : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family src N} {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} (bd : Bounded G H J K R V)

/-- A join in a composite transfer must occur at the final step when
both intermediate copies are known. -/
theorem joined_after (left : T.send x = some y) (right : T.send (flip x) = some (flip y))
    (both : Joined (after T U).send x) : Joined U.send y := by
  obtain ⟨z,a,b⟩ := both
  unfold after at a b
  simp only [left,right,Option.bind_some] at a b
  exact ⟨z,a,b⟩

private theorem targetWalk {E : Edge (Set Cell) ℝ → Prop}
    (carry : Carries T.send u w) (each : ∀ e ∈ u, E e) (sw : Switches flip w) :
    T.walk E w := by
  refine ⟨sw,?_⟩
  clear sw
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons => contradiction
  | cons e u ih =>
    cases w with
    | nil => contradiction
    | cons f w =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | tail
      · exact ⟨e,each e List.mem_cons_self,carry.1,carry.2.1⟩
      · exact ih carry.2.2 (fun d h => each d (List.mem_cons_of_mem _ h)) g tail

namespace Chart
variable (c : Chart m i C)

/-- A uniform missing switch in the current panel breaks each original
fiber in the corresponding region, even after many intact transports. -/
theorem composite_broken (whole : wholePart C W) (lost : Gap (change G J R V) (C,W)) :
    Broken (after c.tr (fromChange bd)).send (c.layer.rows c.row.slot) (c.row.region W) := by
  obtain ⟨j,hj,g⟩ := lost
  change j < C.len at hj
  have hj' : j < c.root.len := hj.trans_eq c.trace.len
  rintro _ ⟨a,ha,rfl⟩ _
  have len := c.row.len
  refine ⟨j,by omega,?_⟩
  rw [c.row.row a ha.1 j hj']
  rw [← c.trace.part_eq whole.2.2.1] at ha
  obtain ⟨forward,reverse⟩ := c.trace.ports j hj a ha.1
  intro joined
  have last := joined_after (T:=c.tr) (U:=fromChange bd)
    (x:=c.root.row j a) (y:=C.row j a) forward reverse (joined_flip _ _ |>.mp joined)
  exact g a ha (joinedTogether bd last)

theorem gap_count (whole : wholePart C W) (lost : Gap (change G J R V) (C,W))
    (sw : Switches flip u) (each : ∀ e ∈ u, piece (C,W) e.1 e.2)
    (carry : Carries (fromChange bd).send u w) (sw' : Switches flip w) :
    hits c.flag u ≤ 1 := by
  have walk : c.tr.walk (c.row.book.Arc (c.row.region W)) u := by
    refine ⟨sw,?_⟩
    intro e he
    obtain ⟨x,y,edge,sent⟩ := c.trace.back_edge (each e he)
    exact ⟨(x,y),c.row.arcOfEdge edge,sent⟩
  obtain ⟨v,prior,_,arcs,_⟩ := c.tr.invert walk
  have both := composeWord (T:=c.tr) (U:=fromChange bd) prior carry
  have graph := targetWalk (T:=after c.tr (fromChange bd)) both arcs sw'
  have bound := c.row.book.broken_count _ (c.composite_broken bd whole lost) graph
  unfold flag
  rw [← prior.hits_eq (c.tr.paint _),both.hits_eq ((after c.tr (fromChange bd)).paint _)]
  exact bound

theorem gap (whole : wholePart C W) (lost : Gap (change G J R V) (C,W))
    (sw : Switches flip u) (each : ∀ e ∈ u, piece (C,W) e.1 e.2)
    (carry : Carries (fromChange bd).send u w) (sw' : Switches flip w) :
    c.permits u :=
  .inl (c.gap_count bd whole lost sw each carry sw')

end Chart
end MISR.Integration.Destination.Native.Reseal
