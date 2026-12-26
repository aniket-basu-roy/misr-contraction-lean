module
public import RenderLists
public import RenderNative
public import RenderDrawing
public import RenderLanding
@[expose] public section

/-! Reduction to physical list installation. The construction of the
geometric frame and the cost of storing it are consequences. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open MISR.Integration.Global Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h} {A : Landing D t e}

structure NativeWork (I : A.Images) (F : Stage t) where
  lists : ℕ → ℕ
  pending : ℕ → ℕ
  initial : lists 0 ≤ Plan.Round.total (m k) A.Y
  atoms : pending 0 ≤ A.P.ids.length
  steps : ∀ j, j < rounds (m k) →
    Counts (m k) (lists j) (pending j) (lists (j+1)) (pending (j+1))
  finalCount : Plan.Round.total (m k) F.L ≤ lists (rounds (m k))
  stats : RoundStats (m k) (rounds (m k))
  active : stats.pending 0 ≤ (h.q.free \ t.q.free).card
  skipped : Fin (m k) → Finset ι
  charge : (∑ v, (skipped v).card) ≤
    sumLt stats.charged (rounds (m k)) + m k * stats.pending (rounds (m k))
  reserve : ι → Option (Fin (m k))
  old : ∀ v f, Safe (I.atlas v) f → F.kept v f
  fresh : ∀ i ∈ h.q.free \ t.q.free, ∀ j, j.bar = S i →
    ∀ f, ActualEdge t.A t.book.R j f →
      ∀ a x, (A.P.pending a).pair.dom x → (A.P.pending a).pair.tip false x = f.1 →
        (A.P.pending a).pair.tip true x = f.2 →
        ∀ v, i ∉ skipped v → reserve i ≠ some v → F.kept v f

noncomputable def NativeWork.render {I : A.Images} {F : Stage t}
    (w : NativeWork I F) : Work I F.frame where
  lists := w.lists
  pending := w.pending
  beginLists := by
    have b := sumPerVersion (List.finRange (m k)) (fun v => Plan.Round.size (A.Y v.val))
      (Destination.allowance k D.size t.A.M.ncard) (fun v => (A.out v).count)
    rw [List.length_finRange] at b
    exact w.initial.trans b
  beginPending := w.atoms
  steps := w.steps
  finish := F.list_cost.trans w.finalCount
  stats := w.stats
  active := w.active
  skipped := w.skipped
  charge := w.charge
  reserve := w.reserve
  old := fun v f h => (F.safe_iff v f).mpr (w.old v f h)
  fresh := fun i hi j bar f actual a x hx l r v live owns =>
    (F.safe_iff v f).mpr (w.fresh i hi j bar f actual a x hx l r v live owns)

theorem installation (build :
    ∀ {g : Rules ι} {h t : Level S B (m k) (s k)} {e},
      Advance g MateRound.neutralPolicy h e t → t.A.M.Nonempty → gap k ≤ e →
      Stopped S B g (gap k * e) h.q →
      ∀ (D : FrameData h) (A : Landing D t e) (I : A.Images),
        ∃ F : Stage t, Nonempty (NativeWork I F)) : Installation B S k := by
  intro g h t e adv active low stop D A I
  obtain ⟨F,⟨w⟩⟩ := build adv active low stop D A I
  exact ⟨F.frame,⟨w.render⟩⟩

end MISR.Integration.Destination.Native.Render
