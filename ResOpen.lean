module
public import ResTable
@[expose] public section

/-! Reopening a moving window after an arbitrary history of intact transfers.
Subdivide at the birth phases, lift each walk to the exact birth book, and
read the resulting permission through the full transfer chain. -/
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

namespace Chart
variable (c : Chart m i C)

/-- The alternatives used by the subdivision give the actual birth-book
permission, including empty walks. A layer-level offer alone would not
identify which source strip supplies the permission. -/
theorem birthTileLegal
    (kind : (∃ b, X ⊆ c.mount.region (a:=c.row) (p:=(c.root,W)) b) ∨
      ¬ ∃ x ∈ X, c.root.h (c.root.h x) ∈ X)
    (sw : Switches flip u) (each : ∀ e ∈ u, edges c.root (part c.root X) e.1 e.2) :
    c.row.book.legal u := by
  refine ⟨sw,fun f hf => c.row.book.forget (c.row.arcOfEdge (W:=X) (each f hf)),?_⟩
  rcases kind with ⟨b,sub⟩ | short
  · by_cases empty : u = []
    · subst u
      exact .inl (Nat.zero_le _)
    right
    apply glueRuns c.row.book.opposite c.mount.deterministic empty sw
    intro e he
    rcases each e he with f|f
    · exact c.mount.regionArc (a:=c.row) (p:=(c.root,W)) c.trace.start b sub f
    · exact Mount.reverseAuth (c.mount.regionArc (a:=c.row) (p:=(c.root,W)) c.trace.start b sub f)
  · exact .inl (Short.count c.row c.trace.start short sw each)

/-- The same tile contains the whole physical lift. This keeps the
partition of the birth cycle unchanged through any number of transfers. -/
theorem birthTileLift {T : Fin s → Set ℝ} (h : Partition (c.root,W) T)
    (kind : ∀ j, (∃ b, T j ⊆ c.mount.region (a:=c.row) (p:=(c.root,W)) b) ∨
      ¬ ∃ x ∈ T j, c.root.h (c.root.h x) ∈ T j)
    (sw : Switches flip w) (each : ∀ e ∈ w, kept (C,W) T e.1 e.2) :
    ∃ u, Carries c.tr.send u w ∧ c.row.book.legal u ∧
      ∃ j, ∀ e ∈ u, edges c.root (part c.root (T j)) e.1 e.2 := by
  obtain ⟨j,all⟩ := commonTile (p:=(C,W)) c.trace.valid h sw each
  have graph : c.tr.walk (fun e => edges c.root (part c.root (T j)) e.1 e.2) w := by
    refine ⟨sw,?_⟩
    intro e he
    obtain ⟨x,y,edge,sent⟩ := c.trace.back_edge (all e he)
    exact ⟨(x,y),edge,sent⟩
  obtain ⟨u,carry,us,g,_⟩ := c.tr.invert graph
  exact ⟨u,carry,c.birthTileLegal (kind j) us g,j,g⟩

/-- Every authorized return and every primitive edge kept at birth
remains kept on the current physical copy, in either direction. -/
theorem birthTileSave {T : Fin s → Set ℝ} (whole : wholePart C W)
    (h : Partition (c.root,W) T)
    (save : ∀ x y, piece (c.root,W) x y →
      (c.row.book.F (x,y) = false ∨ Authorized c.row.book (x,y)) → kept (c.root,W) T x y)
    (edge : piece (C,W) x y) (ok : c.flag (x,y) = false ∨ c.authorized (x,y)) :
    kept (C,W) T x y := by
  obtain ⟨a,b,old,sent⟩ := c.trace.back_edge (W:=W) edge
  have safe : c.row.book.F (a,b) = false ∨ Authorized c.row.book (a,b) :=
    ok.imp (fun cold => (c.tr.paint _ _ _ _ _ sent.1 sent.2).trans cold)
      (c.authorized_iff sent).mp
  obtain ⟨j,ej⟩ := save a b old safe
  exact ⟨j,c.trace.fwd_edge ((h.1 j).trans whole.2.2.1) ej sent⟩

theorem reopen (whole : wholePart C W) (mv : Moving (C,W)) :
    ∃ T : Fin s → Set ℝ, Partition (C,W) T ∧
      (∀ x y, piece (C,W) x y → (c.flag (x,y) = false ∨ c.authorized (x,y)) →
        kept (C,W) T x y) ∧
      ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, kept (C,W) T e.1 e.2) → c.permits w := by
  obtain ⟨T,h,_,save,kind,_⟩ := c.mount.subdivision (p:=(c.root,W)) (a:=c.row)
    (c.trace.moving mv) c.trace.start (c.trace.domain whole)
  refine ⟨T,h,fun _ _ => c.birthTileSave whole h save,?_⟩
  intro w sw each
  obtain ⟨u,carry,legal,_⟩ := c.birthTileLift h kind sw each
  exact c.row.permittedOfLegal c.tr sw carry legal

end Chart
end MISR.Integration.Destination.Native.Reseal
