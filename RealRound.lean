module
public import EndTransfer
public import OverlayCount
@[expose] public section

namespace MISR.Integration
open Lax610153.Groups Lax610153.TimeRanges
open MISR.Walk MISR.Walk.Marked MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic MISR.Walk.Overlay.Plan

theorem completeReal : MISR.Walk.Marked.Complete ℝ := by
  intro A live bounded
  exact ⟨sSup {x | A x},fun _ h => le_csSup bounded h,
    fun _ h => csSup_le live (fun x hx => h x hx)⟩

/-- A real contraction round supplies both the list recurrence and the
conditions needed by the end-piece transfer. No separate count hypotheses. -/
theorem install_real {J : Type} {M n : ℕ} {mate : Tick → Option Tick}
    {L : ℕ → Layer ℝ (Set Cell) ℝ n mate}
    (F : Family J ℝ M L) (res : Fin M) (full : ∀ i, (F.pending i).FullLegs)
    (old : Catalog M L) (maps : old.HasMaps) (matched : old.Matched)
    (history : Staggered (Set Cell) ℝ M (oldOffers L)) :
    ∃ D : DecisionData (F.plan completeReal res), D.Valid ∧
    ∀ π : List (F.plan completeReal res).Atom,
      let R := F.round completeReal res full D π
      let U := F.displays completeReal res
      ∃ z, ∃ out : ℕ → Layer ℝ (Set Cell) ℝ z R.next, ∃ books : Catalog M out,
        R.Installed (R.table U) out ∧ books.HasMaps ∧ books.Matched ∧
        Staggered (Set Cell) ℝ M (oldOffers out) ∧
        Nonempty (Counts M (Round.total M L) F.ids.length (Round.total M out) R.losses.length) ∧
        primitiveRows M out ≤ 2^(M-1) * Round.total M out ∧
        ∀ V : Lax610153.Availability.Systems M, Lax610153.Availability.invariant 2
          (readAt R.next V (oldOffers out)) := by
  obtain ⟨D,valid,_⟩ := F.from_full_links completeReal res full
  refine ⟨D,valid,?_⟩
  intro π R U
  obtain ⟨z,out,books,packed,_,a,b,_⟩ := R.rebuild_ends U old maps matched history.invariant
  have past : Staggered (Set Cell) ℝ M (oldOffers out) :=
    .rebuild R U history packed.1
  exact ⟨z,out,books,packed,a,b,past,
    ⟨F.installed_counts completeReal res full D π (R.table U) packed⟩,
    rows_cap books past, binary_availability past.invariant R.next⟩

end MISR.Integration
