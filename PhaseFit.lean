module
public import Mounted
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone zone_mono)

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {M : Family s} {F : Lax610153.Walks.System} {D : Set (Slice s)}

structure PhasePolicy (F : Lax610153.Walks.System) (p : Slice s)
    (a : RowChart m i L p.1) (T : Fin s → Set ℝ) : Prop where
  save : ∀ x y, piece p x y →
    (Gap F p ∨ a.book.F (x,y) = false ∨ Authorized a.book (x,y)) → kept p T x y
  lift : Gap F p ∨ (∀ w : Word Tick, Switches flip w →
    (∀ e ∈ w, kept p T e.1 e.2) → L.offer w)

def PhaseFitted (rows : Rows m i L M) (div : Division M.rings F D) (Z : Split F D) :=
  ∀ p, ∀ hp : p ∈ openedSet F D,
    PhasePolicy F p (rows p.1 (div.parent p hp.1)) (Z.cell p)

abbrev MountedRows (rows : Rows m i L M) := ∀ C hc, Nonempty (Mount (rows C hc).book)
end MISR.Integration.Destination.Native
