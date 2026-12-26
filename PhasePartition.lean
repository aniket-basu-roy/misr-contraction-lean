module
public import PhaseInside
public import PhaseFit
public import ZonePartition
public import ShortLift
public import CommonTile
@[expose] public section

/-! Subdivide by the original phases of the installed book. Each whole
phase lies in one piece. A piece can fill a gap between phases only
when no walk in the piece can use two turns. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {m n i s : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1} {T : Fin s → Set ℝ}
    {F : Lax610153.Walks.System} {M : Family s} {D : Set (Slice s)}

namespace Mount
variable (H : Mount a.book)

def Unsplit (T : Fin s → Set ℝ) : Prop :=
  ∀ b : Phase a.book, ∀ x ∈ H.region (p:=p) b, ∀ y ∈ H.region (p:=p) b,
    ∃ j, x ∈ T j ∧ y ∈ T j

theorem saveArc (partn : Partition p T) (stay : H.Unsplit (p:=p) T) {x y : Tick}
    (e : arc p.1 (part p.1 p.2) x y) (ok : a.book.F (x,y) = false ∨ Authorized a.book (x,y)) :
    ∃ j, arc p.1 (part p.1 (T j)) x y := by
  obtain ⟨v,hv,l,hl,w,hw,r,hr,st,rfl,rfl⟩ := e
  have pair : ∃ j, time v ∈ T j ∧ time w ∈ T j := by
    rcases st with ⟨_,eq,_⟩|⟨last,step,z⟩
    · subst w
      obtain ⟨j,hj,_⟩ := partn.2.2 _ hv.2
      exact ⟨j,hj,hj⟩
    · have same : l = (L.rows a.slot).d := by have := a.len; omega
      rw [same,z] at ok
      have hot := a.book.hot _ (a.turn _ hv.1 _ hw.1 step)
      obtain ⟨b,left,right⟩ := H.turnInside (p:=p) hv hw step
        (ok.resolve_left (fun bad => Bool.false_ne_true (bad.symm.trans hot)))
      exact stay b _ left _ right
  obtain ⟨j,z,u⟩ := pair
  exact ⟨j,v,⟨hv.1,z⟩,l,hl,w,⟨hw.1,u⟩,r,hr,st,rfl,rfl⟩

theorem save (partn : Partition p T) (stay : H.Unsplit (p:=p) T) {x y : Tick}
    (e : piece p x y) (ok : a.book.F (x,y) = false ∨ Authorized a.book (x,y)) :
    kept p T x y := by
  rcases e with e|e
  · obtain ⟨j,u⟩ := H.saveArc partn stay e ok
    exact ⟨j,.inl u⟩
  · obtain ⟨j,u⟩ := H.saveArc partn stay e
      (ok.imp (fun c => (a.book.fswap (x,y)).trans c) reverseAuth)
    exact ⟨j,.inr u⟩

/-- Disjoint convex native phases are cut out at their own physical
addresses. Only the gaps and unions supporting at most one return
use the coarse numbering. The conclusion is independent of transfer. -/
theorem subdivision (mv : Moving p) (reg : Regular p.1) (whole : wholePart p.1 p.2) :
    ∃ T : Fin s → Set ℝ, Partition p T ∧ H.Unsplit (p:=p) T ∧
      (∀ x y, piece p x y → (a.book.F (x,y) = false ∨ Authorized a.book (x,y)) →
        kept p T x y) ∧
      (∀ j, (∃ b, T j ⊆ H.region (p:=p) b) ∨ ¬ ∃ x ∈ T j, p.1.h (p.1.h x) ∈ T j) ∧
      ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, kept p T e.1 e.2) → L.offer w := by
  let Z := Set.range (H.region (p:=p) (a:=a))
  have sub : ∀ z ∈ Z, z ⊆ p.2 := by rintro _ ⟨_,rfl⟩ _ h; exact h.1
  have conv : ∀ z ∈ Z, z.OrdConnected := by
    rintro _ ⟨b,rfl⟩
    exact H.region_convex reg whole b
  have dis : ∀ z ∈ Z, ∀ u ∈ Z, ∀ x ∈ z, x ∈ u → z = u := by
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _ x y
    rw [H.region_unique reg x y]
  obtain ⟨T,partn,fill,pieces⟩ := zonePartition mv reg Z sub conv dis
  have stay : H.Unsplit (p:=p) T := fun b => fill _ ⟨b,rfl⟩
  have kind (j : Fin s) : (∃ b, T j ⊆ H.region (p:=p) b) ∨ ¬ ∃ x ∈ T j, p.1.h (p.1.h x) ∈ T j := by
    rcases pieces j with ⟨_,⟨b,rfl⟩,u⟩|u
    · exact .inl ⟨b,u⟩
    · exact .inr u
  refine ⟨T,partn,stay,fun _ _ => H.save partn stay,kind,?_⟩
  intro w sw each
  obtain ⟨j,all⟩ := commonTile reg partn sw each
  rcases kind j with ⟨b,u⟩|short
  · exact H.regionLift reg b u sw all
  · exact shortLift (p:=p) a reg short sw all

end Mount
end MISR.Integration.Destination.Native
