module
public import ClockChecks
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs

variable {s : ℕ} {F : Lax610153.Walks.System} {D : Set (Slice s)}

structure Split (F : Lax610153.Walks.System) (D : Set (Slice s)) where
  cell : Slice s → Fin s → Set ℝ
  inside : ∀ p ∈ openedSet F D, ∀ j, cell p j ⊆ p.2
  convex : ∀ p ∈ openedSet F D, ∀ j, (cell p j).OrdConnected
  cover : ∀ p ∈ openedSet F D, ∀ x ∈ p.2, ∃! j, x ∈ cell p j

def Split.rel (Z : Split F D) (M : Family s) : Lax610153.Walks.System :=
  fun x y => M.path x y ∨ ∃ p ∈ openedSet F D, ∃ j, edges p.1 (part p.1 (Z.cell p j)) x y

noncomputable def Split.next (Z : Split F D) (M : Family s) : Family s :=
  ⟨moved F (Z.rel M), frozen F D⟩

theorem Split.sub (Z : Split F D) (M : Family s) {x y : Tick}
    (e : Z.rel M x y) : active M F D x y := by
  rcases e with h|⟨p,hp,j,h⟩
  · exact .inl h
  · exact .inr ⟨p,hp,edges_weaken (fun _ hv => ⟨hv.1,Z.inside p hp j hv.2⟩) h⟩

end MISR.Integration.Destination.Native
