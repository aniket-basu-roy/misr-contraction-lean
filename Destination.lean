module
public import Fresh
@[expose] public section

namespace MISR.Integration.Destination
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
    {ι : Type} [DecidableEq ι] {S : ι → Segment} {w t : State ι} {d : ℕ}

open Lax610153.Intervals (added)
variable {M : Fin (m k) → Family (s k)} {V : Fin (m k) → Paths}

theorem transferAllowance {k q b s₀ p₀ pad : ℕ} (hk : 0 < k)
    (rows : s₀ ≤ 2^(16*m k)*(q+b))
    (overhead : pad + p₀ ≤ 90000*(q+b)) :
    pad + s₀ + p₀ ≤ 2^(30*m k)*(q+b) := by
  have h := (sBounds hk).2.2
  have room : 90000 ≤ 2^(16*m k) :=
    (by decide : 90000 ≤ 2^17).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have bnd := overhead.trans (Nat.mul_le_mul_right (q+b) room)
  have e : 2^(16*m k) + 2^(16*m k) ≤ 2^(30*m k) := by
    rw [← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f := Nat.mul_le_mul_right (q+b) e
  rw [Nat.add_mul] at f
  omega

theorem destination (step : GeometricStep S t d G T H J K) (pr : Progress w t G H J K r u)
    (spines : T.M.ncard ≤ b) (src : SourceData r M V L q) (hk : 0 < k) :
    ∃ D W Y, Simultaneous r u (change G J r.R u.R) M q b D W Y ∧
      ∃ P : PendingSet (added G H K) Y (m k) (fresh G H K u.R),
        P.ids.length ≤ (meetings G H).ncard ∧
        previousSize T + u.D.ncard + Plan.Round.total (m k) Y + P.ids.length
          ≤ 2^(30*m k)*(q+b) ∧
        previousSize T + u.D.ncard + primitiveRows (m k) Y + P.ids.length
          ≤ 2^(30*m k)*(q+b) := by
  obtain ⟨D,W,Y,out⟩ := simultaneous step pr spines src hk
  obtain ⟨P,small⟩ := pendingFamily step pr.bounded out
  have a := src.price
  unfold Lax610153.RowAccounting.size at a
  have g := step.count
  have h := pr.count
  have overhead : previousSize T + u.D.ncard + P.ids.length ≤ 90000*(q+b) := by
    omega
  exact ⟨D,W,Y,out,P,small,transferAllowance hk out.total overhead,
    transferAllowance hk out.rows overhead⟩

end MISR.Integration.Destination

#print axioms MISR.Integration.Destination.oneVersion
#print axioms MISR.Integration.Destination.simultaneous
#print axioms MISR.Integration.Destination.pendingFamily
#print axioms MISR.Integration.Destination.destination
