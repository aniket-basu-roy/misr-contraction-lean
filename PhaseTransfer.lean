module
public import PhaseDestination
public import PhaseSplit
public import BirthPermitPacked
@[expose] public section

/-! The simultaneous version constructor using native phases only. -/
namespace MISR.Integration.Destination.Native.Fresh
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record Progress)
open Lax610153.StripFamily (onRing Ready protectedPairs)
open Lax610153.RowAccounting (rendered totalRows)
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer
open Lax610153.CycleDivision Lax610153.Spines Lax610153.Combs Lax610153.Update
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k n q b : ℕ} {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {mate : Tick → Option Tick} {L : ℕ → Space n mate}
    {ι : Type} {S : ι → Segment} {w t : State ι} {d : ℕ}

open Lax610153.Intervals (Arc ValidArc added)
variable {M : Fin (m k) → Family (s k)} {V : Fin (m k) → Paths}
    {rows : NativeRows L M}
    {Y : ℕ → Space (capacity k q b) (priorMate r (change G J r.R u.R))}

open Lax610153.Definitions Lax610153.Extensions Lax610153.Deletions Lax610153.Required

/-- A surviving rod has one physical image in all versions. An old protected
return authorized by a native run is preserved in every such version. -/
def SavesReturns (A T : Source B) (r : Record A (m k) (s k)) (u : Record T (m k) (s k))
    {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    (bd : Bounded G H J K r.R u.R) (charts : NativeRows L M)
    (Y : ℕ → Space (capacity k q b) (priorMate r (change G J r.R u.R))) :=
  A.D ⊆ T.D → A.M ⊆ T.M →
  ∀ j e, ActualEdge A r.R j e → j ∉ discarded T →
    ∃ f, ActualEdge T u.R j f ∧ Sent (fromChange bd).send e f ∧
      ∀ v : Fin (m k), ∀ C, ∀ hc : C ∈ (M v).rings, guard C e.1 e.2 →
        Authorized (charts v C hc).book e → (Y v.val).offer [f] ∧ (Y v.val).offer [f.swap]

variable [DecidableEq ι]

theorem destinationPhases (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u) (spines : T.M.ncard ≤ b)
    (src : SourceData r M V L q) (hk : 0 < k) (charts : NativeRows L M)
    (mounted : ∀ v, MountedRows (charts v)) :
    let F := change G J r.R u.R
    ∃ Y : ℕ → Space (capacity k q b) (priorMate r F),
      (∀ v : Fin (m k), Realized pr.bounded v L (M v) (charts v) q b (Y v.val)) ∧
      SavesReturns (q:=q) (b:=b) A T r u pr.bounded charts Y ∧
      LocalLift (m k) (fromChange pr.bounded).send (oldOffers L) (oldOffers Y) ∧
      Staggered (Set Cell) ℝ (m k) (oldOffers Y) ∧ Invariant (m k) (oldOffers Y) ∧
      (∀ v : Fin (m k), Owns (Y v.val) (states u)) ∧
      ∃ P : PendingSet (added G H K) Y (m k) (fresh G H K u.R),
        P.ids.length ≤ (meetings G H).ncard ∧
        previousSize T + u.D.ncard + Plan.Round.total (m k) Y + P.ids.length
          ≤ 2^(30*m k)*(q+b) ∧
        previousSize T + u.D.ncard + primitiveRows (m k) Y + P.ids.length
          ≤ 2^(30*m k)*(q+b) := by
  intro F
  obtain ⟨Z,out,rest⟩ := destinationCuts step pr spines src hk charts
    (fun v _ div why => phaseSplit (charts v) (mounted v) (src.rings v).regular div why)
  refine ⟨Z,out,?_,rest⟩
  intro keep marks j e old ok
  obtain ⟨f,af,sent⟩ := old.transfer step keep marks ok pr.bounded
  refine ⟨f,af,sent,?_⟩
  intro v C hc guard auth
  have yes : (Z v.val).offer [f] := (out v).save hc guard (.inr auth)
    ((change_iff pr.bounded _ _).mp sent.1) ((change_iff pr.bounded _ _).mp sent.2)
  exact ⟨yes,(Z v.val).reverse yes⟩

end MISR.Integration.Destination.Native.Fresh
