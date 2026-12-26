module
public import IterateNext
public import CarveAll
public import Fuse
@[expose] public section
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Bands (states)
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic
open Destination (Space)
open Destination.Native.Reseal Destination.Native.Render Election
open scoped Classical
variable {B : Cell} {A : Source B} {k : ℕ} {r : Record A (m k) (s k)} {ι : Type}
open Lax610153.CyclicStrip Lax610153Proofs
open Destination.Native (Authorized)
open RealPL (CoreFringe)
namespace State
variable (Y : State r ι) (a : Fin (m k))
    (d : DecisionData (Y.F.plan completeReal a)) (π : List (Y.F.plan completeReal a).Atom)
    {z : ℕ} (out : ℕ → Space z (Y.round a d π).next)
    (b : Pages (Y.round a d π) (Y.F.displays completeReal a) out)
    (u : Destination.Native.Render.Slots (Y.round a d π) (Y.F.displays completeReal a) out → Fin (s k))
    (Q : Destination.Native.Render.Slots (Y.round a d π) (Y.F.displays completeReal a) out → Finset (Set ℝ))
    (T : Destination.Native.Render.Slots (Y.round a d π) (Y.F.displays completeReal a) out → Set ℝ → Fin (s k) → Set ℝ)
    [Fintype ι]

abbrev Stock := ∀ v : Fin (m k), Pieces (Y.L v.val) (m k) v.val (s k)

def Fits :=
  let H := fromPages b (Y.X.resolve a) Y.pair
  ∀ j, CoreFringe (H.C j).h (H.C j).num (s k) (u j) (Lax610153.Bands.time '' (H.C j).base) (Q j) ∧
    (∀ live : (Destination.Native.Render.middle (u j) (H.C j)).Nonempty, Regular (center (u j) (H.C j)) ∧
      (startCenter (u j) (H.a j) (H.mounts j) (H.rows j) live).Available (H.L j)) ∧
    (∀ W ∈ Q j, Border (H.a j) W (T j W)) ∧
    ∀ i, Eligible b (Y.X.resolve a) Y.pair j i →
      ¬ H.lost u j.val.1 i →
      Edges (H.C j) (u j) (Q j) (T j) (Y.pair i).1 (Y.pair i).2

def Gains (v : Fin (m k)) (e : Tick × Tick) : Prop :=
  (Y.round a d π).BridgeEdge v e.1 e.2 ∨
    ∃ j : Destination.Native.Render.Slots (Y.round a d π) (Y.F.displays completeReal a) out, j.val.1 = v ∧ (b j).book.turn e ∧
      (Stationary (center (u j) (b j).d.cycle) e ∨ (Authorized (b j).book e ∧
        Edges (b j).d.cycle (u j) (Q j) (T j) e.1 e.2))

end State

def UpdateRule (k : ℕ) : Prop :=
  ∀ {B : Cell} {A : Source B} {r : Record A (m k) (s k)} {ι : Type} [Fintype ι]
    (Y : State r ι) (a : Fin (m k))
    (d : DecisionData (Y.F.plan completeReal a)) (π : List (Y.F.plan completeReal a).Atom)
    {z : ℕ} (out : ℕ → Space z (Y.round a d π).next)
    (_pk : (Y.round a d π).Packed (Y.tables a d π) out)
    (b : Pages (Y.round a d π) (Y.F.displays completeReal a) out)
    (u Q T), Y.Fits a d π out b u Q T →
    ∀ f : Y.Stock,
    ∃ g : ∀ v : Fin (m k), Pieces (Norm.layer (out v.val)) (m k) v.val (s k),
      ∀ v e, Kept (Y.L v.val) (f v) e ∨ Y.Gains a d π out b u Q T v e →
        Kept (Norm.layer (out v.val)) (g v) e

end MISR.Integration.Iteration
