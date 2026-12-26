module
public import Fuse
public import IterateNorm
@[expose] public section

/-! The normalized layer changes path coordinates only. Copy each
cyclic fragment at its original index. The set of protected edges is
unchanged, in both directions, including all auxiliary parameters. -/
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges
open Destination Destination.Native.Render

variable {n k : ℕ} {mate : Tick → Option Tick} {L : Space n mate} {v : Fin (m k)}

theorem normalized_iff (f : Pieces L (m k) v.val (s k)) :
    ∃ g : Pieces (Norm.layer L) (m k) v.val (s k), ∀ e, Kept L f e ↔ Kept (Norm.layer L) g e := by
  let back (j : Loop (Norm.layer L)) : Loop L :=
    ⟨j.val,(Norm.live L j.val).mp j.property.1,j.property.2⟩
  let send (j : Loop L) : Loop (Norm.layer L) :=
    ⟨j.val,(Norm.live L j.val).mpr j.property.1,j.property.2⟩
  let g : Pieces (Norm.layer L) (m k) v.val (s k) := fun j =>
    (f (back j)).copy (Norm.same _ j.property.2) rfl
  refine ⟨g,fun e => or_congr ?_ ?_⟩
  · exact exists_congr fun j => and_congr Iff.rfl
      (Norm.any L j (fun t => (L.rows j).Adj t e.1 e.2)).symm
  · exact ⟨fun ⟨j,h⟩ => ⟨send j,h⟩,fun ⟨j,h⟩ => ⟨back j,h⟩⟩

theorem normalized (f : Pieces L (m k) v.val (s k)) :
    ∃ g : Pieces (Norm.layer L) (m k) v.val (s k), ∀ e, Kept L f e → Kept (Norm.layer L) g e := by
  obtain ⟨g,h⟩ := normalized_iff f
  exact ⟨g,fun e => (h e).mp⟩

end MISR.Integration.Iteration
