module
public import EndCatalog
public import PhaseTransfer
@[expose] public section

/-! Select the native books from the rebuild without changing any
physical chart. Two readings agree on turns by the singleton test. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.CyclicStrip
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {m n i s : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {C : Cycle s}

def Certified (m i : ℕ) (L : Space n mate) :=
  ∀ r, (L.rows r).cyclic = true → (∃ x, (L.rows r).dom x) →
    ∃ D : Book m i (L.rows r), D.Native L r ∧ Narrow D ∧ Nonempty (Mount D)

def rebook (a : RowChart m i L C) (D : Book m i (L.rows a.slot)) (ok : D.Native L a.slot) :
    RowChart m i L C where
  slot := a.slot
  book := D
  stored := ok
  coord := a.coord
  len := a.len
  live := a.live
  row := a.row
  turn := by
    have eq : a.book.turn = D.turn :=
      Book.same_turn (W:= L.cyclicWords a.slot) a.stored.2 ok.2
    rw [← eq]
    exact a.turn

theorem certified_choice (a : RowChart m i L C) (reg : Regular C) (h : Certified m i L) :
    ∃ b : RowChart m i L C, Nonempty (Mount b.book) ∧ Narrow b.book ∧
      b.slot = a.slot ∧ b.coord = a.coord := by
  obtain ⟨x,hx⟩ := reg.band.nonempty
  obtain ⟨D,ok,narrow,mt⟩ := h a.slot a.stored.1 ⟨_,a.live x hx⟩
  exact ⟨rebook a D ok,mt,narrow,rfl,rfl⟩

variable {Y : ℕ → Space n mate} {M : Fin m → Family s}

theorem recertify (charts : NativeRows Y M) (reg : ∀ v, ∀ C ∈ (M v).rings, Regular C)
    (h : ∀ v : Fin m, Certified m v.val (Y v.val)) :
    ∃ rows : NativeRows Y M, (∀ v, MountedRows (rows v)) ∧
      ∀ v C hc, Narrow (rows v C hc).book ∧ (rows v C hc).slot = (charts v C hc).slot ∧
        (rows v C hc).coord = (charts v C hc).coord := by
  let cert := fun v C hc => certified_choice (charts v C hc) (reg v C hc) (h v)
  exact ⟨fun v C hc => (cert v C hc).choose,
    fun v C hc => (cert v C hc).choose_spec.1,fun v C hc => (cert v C hc).choose_spec.2⟩

end MISR.Integration.Destination.Native

namespace MISR.Walk.Overlay.Plan.Round
open MISR.Integration.Destination MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.CyclicStrip
open Cyclic Marked Opened

variable {m n : ℕ} {J : Type} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {B : Plan J ℝ m L} (R : Round B)
    (U : Displays B) {N : Nat} (out : Nat → Space N R.next)
    (h : R.Packed (R.table U) out)

include h in
theorem packed_supplies {s : ℕ} {M : Fin m → Family s}
    (charts : NativeRows out M) (reg : ∀ v, ∀ C ∈ (M v).rings, Regular C)
    (old : ∀ v : Fin m, Certified m v.val (L v.val)) :
    ∃ rows : NativeRows out M, (∀ v, MountedRows (rows v)) ∧
      ∀ v C hc, Narrow (rows v C hc).book ∧ (rows v C hc).slot = (charts v C hc).slot ∧
        (rows v C hc).coord = (charts v C hc).coord :=
  recertify charts reg (fun v => R.mounted_rebuild v U out h (old v))

end MISR.Walk.Overlay.Plan.Round
