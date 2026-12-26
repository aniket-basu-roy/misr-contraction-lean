module
public import PartialRank
public import PartialLift
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {m n i s : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1} {T : Fin s → Set ℝ}
    {F : Lax610153.Walks.System} {M : Family s} {D : Set (Slice s)}

namespace Mount
variable (H : Mount a.book)
/-- Disjoint convex native phases are cut out at their own physical
addresses. Only the gaps and unions supporting at most one return
use the coarse numbering. The conclusion is independent of transfer. -/
theorem subdivisionClip (mv : Truncated p) (reg : LocalRows p.1) (whole : p.2.OrdConnected ∧ p.2 ⊆ time '' p.1.base) :
    ∃ T : Fin s → Set ℝ, Partition p T ∧ H.Unsplit (p:=p) T ∧
      (∀ x y, piece p x y → (a.book.F (x,y) = false ∨ Authorized a.book (x,y)) →
        kept p T x y) ∧
      (∀ j, (∃ b, T j ⊆ H.region (p:=p) b) ∨ ¬ ∃ x ∈ T j, p.1.h (p.1.h x) ∈ T j) ∧
      ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, kept p T e.1 e.2) → L.offer w := by
  let Z := Set.range (H.region (p:=p) (a:=a))
  have sub : ∀ z ∈ Z, z ⊆ p.2 := by rintro _ ⟨_,rfl⟩ _ h; exact h.1
  have conv : ∀ z ∈ Z, z.OrdConnected := by
    rintro _ ⟨b,rfl⟩
    exact H.region_convexClip reg whole b
  have dis : ∀ z ∈ Z, ∀ u ∈ Z, ∀ x ∈ z, x ∈ u → z = u := by
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ x y
    rw [H.region_uniqueClip reg x y]
  obtain ⟨T,partn,fill,pieces⟩ := zonePartitionClip mv reg Z sub conv dis
  have stay : H.Unsplit (p:=p) T := fun b => fill _ ⟨b,rfl⟩
  have kind (j : Fin s) : (∃ b, T j ⊆ H.region (p:=p) b) ∨ ¬ ∃ x ∈ T j, p.1.h (p.1.h x) ∈ T j := by
    rcases pieces j with ⟨_,⟨b,rfl⟩,u⟩|u
    · exact .inl ⟨b,u⟩
    · exact .inr u
  refine ⟨T,partn,stay,fun _ _ => H.save partn stay,kind,?_⟩
  intro w sw each
  obtain ⟨j,all⟩ := commonTileClip reg partn sw each
  rcases kind j with ⟨b,u⟩|short
  · exact H.regionLiftClip reg b u sw all
  · exact shortLiftClip (p:=p) a reg short sw all

end Mount
end MISR.Integration.Destination.Native
