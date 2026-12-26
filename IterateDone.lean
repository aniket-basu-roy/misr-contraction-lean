module
public import IterateElect
public import IterateInitial
public import FuseFinish
public import FinalRendering
@[expose] public section

/-! The loss, history, and list-size witnesses are obtained for all of
the scheduled elections from the same chain of installed physical layers. -/
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Levels Lax610153.Predecessor
open MISR.Integration.Global Destination.Native.Render
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open scoped Classical

theorem deferred_of_update (make : ∀ k, 2 < k → UpdateRule k) : DeferredInstallation := by
  intro k hk ι B _size S V _input g h t e adv _live _floor _stop D A p _many
  have pos : 0 < k := by omega
  obtain ⟨I⟩ := A.images
  let Y := initial p adv I
  let f := stock p adv I
  obtain ⟨w⟩ := State.run (make k hk) pos (rounds (m k)) Y f
  obtain ⟨F,count,kept⟩ := finish (t:=t) pos w.Z w.g
  refine ⟨I,F,⟨w.lists,w.pending,w.initial.le,w.atoms.le,w.steps,?_,
    w.stats,w.active.le,w.skipped,w.charge,w.reserve,?_,?_⟩⟩
  · rw [w.finalCount]
    exact count
  · exact fun v e h => kept v e (w.old v e (oldStock p adv I v e h))
  · exact fun i v skip away => kept v _ (w.fresh i v skip away)

end MISR.Integration.Iteration
