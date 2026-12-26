module
public import IterateStep
public import SewPieces
@[expose] public section

/-! The physical reconstruction is charged just once, after the last round. -/
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Levels Lax610153.Spines
open Lax610153.Predecessor MISR.Walk.Overlay
open Destination Destination.Native.Render

theorem finish {ι α : Type} {B : Cell} {S : α → Segment} {k : ℕ}
    {t : Level S B (m k) (s k)} (hk : 0 < k) (Y : State t.book ι) (f : Y.Stock) :
    ∃ F : Stage t, Plan.Round.total (m k) F.L ≤ 2^(13*m k)*Plan.Round.total (m k) Y.L ∧
      ∀ (v : Fin (m k)) e, Kept (Y.L v.val) (f v) e → F.kept v e := by
  obtain ⟨F,save,count⟩ := Pieces.stage (t:=t) hk Y.lim Y.hist Y.prior
    (fun v => uniqueRows _ (Y.cover v)) Y.sound f
  exact ⟨F,count,save⟩

end MISR.Integration.Iteration
