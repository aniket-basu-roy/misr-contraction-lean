module
public import FirstTiles
@[expose] public section

/-! A disjoint family of convex native phases induces at most s interval
pieces, keeping any two points of a phase together. Empty slots are allowed. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns

theorem zonePartition {s : ℕ} {p : Slice s} (mv : Moving p) (reg : Regular p.1) (Z : Set (Set ℝ))
    (sub : ∀ z ∈ Z, z ⊆ p.2) (conv : ∀ z ∈ Z, z.OrdConnected)
    (apart : ∀ z ∈ Z, ∀ u ∈ Z, ∀ x ∈ z, x ∈ u → z = u) :
    ∃ T : Fin s → Set ℝ, Partition p T ∧
      (∀ z ∈ Z, ∀ x ∈ z, ∀ y ∈ z, ∃ j, x ∈ T j ∧ y ∈ T j) ∧
      ∀ j, (∃ z ∈ Z, T j ⊆ z) ∨ ¬∃ x ∈ T j, p.1.h (p.1.h x) ∈ T j := by
  obtain ⟨P,ord,bd,constant,good⟩ := firstTiles mv reg Z sub conv apart
  have whole : p.2.OrdConnected := by
    obtain ⟨t,_,_,eq⟩ := mv
    rw [eq]
    exact block_interval reg.numbering (Nat.zero_lt_of_lt p.1.shift.isLt) _ t
  let T := fun j : Fin s => {x ∈ p.2 | P x = j.val}
  refine ⟨T,⟨fun _ _ h => h.1,?_,?_⟩,?_,fun j => good j.val⟩
  · intro j
    constructor
    rintro x hx y hy z ⟨le,ge⟩
    obtain ⟨u,ux⟩ := hx
    obtain ⟨v,vy⟩ := hy
    have m := whole.out u v (show z ∈ Set.Icc x y from ⟨le,ge⟩)
    refine ⟨m,?_⟩
    rcases ord with inc|dec
    · exact Nat.le_antisymm ((inc m v ge).trans vy.le) (ux.ge.trans (inc u m le))
    · exact Nat.le_antisymm ((dec u m le).trans ux.le) (vy.ge.trans (dec m v ge))
  · intro x hx
    exact ⟨⟨_,bd x hx⟩,⟨hx,rfl⟩,fun _ h => Fin.ext h.2.symm⟩
  · intro z hz x hx y hy
    exact ⟨⟨_,bd x (sub z hz hx)⟩,⟨sub z hz hx,rfl⟩,
      ⟨sub z hz hy,constant z hz y hy x hx⟩⟩

end MISR.Integration.Destination.Native
