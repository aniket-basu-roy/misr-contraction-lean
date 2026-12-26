module
public import ResResidue
@[expose] public section
namespace MISR.Integration.Election
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Lax610153.Groups Lax610153.TimeRanges
open scoped Classical
variable {ι α : Type} [Fintype ι]
variable {M N : ℕ} {J : Type} {mate : Tick → Option Tick} {L : ℕ → Destination.Space N mate}

open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic Destination.Native.Reseal

structure Sample (F : Family J ℝ M L) (ι : Type) where
  key : ι → Label J M N
  x : ∀ i, {t // (F.pending (key i).1).cell (key i).2 t}
  listed : ∀ i, (F.treatment (key i)).actual (x i)

namespace Sample
variable {F : Family J ℝ M L} (S : Sample F ι) (r : Fin M)

def Cut (i : ι) := struck (F.treatment (S.key i)) (S.x i) r

def Interior (i : ι) :=
  Round.Both (B:=F.plan completeReal r) (S.key i) (S.x i).val

abbrev Outside := {i : ι // ¬ S.Cut r i ∧ ¬ S.Interior r i}

omit [Fintype ι] in
theorem outside (i : S.Outside r) :
    ∃ p : (F.plan completeReal r).Point, p.atom.parent = S.key i.val ∧ p.t = (S.x i.val).val := by
  exact (F.point_iff completeReal r _ (S.listed i.val)).mpr
    ((classify _ _ (S.listed i.val) r i.property.1).resolve_left i.property.2)

noncomputable def point (i : S.Outside r) := (S.outside r i).choose

theorem first (pos : 0 < M) :
    ∃ a, M * tally (S.Cut a) ≤ Fintype.card ι :=
  average pos S.Cut (fun i => unique _ _ (S.listed i))

variable (D : DecisionData (F.plan completeReal r)) (π : List (F.plan completeReal r).Atom)

def accepted (i : S.Outside r) := D.Accept π (D.key (S.point r i))

theorem ordering : ∃ π ∈ orders D.atoms,
    tally (fun i => ¬ S.accepted r D π i) ≤ 2 * tally (S.accepted r D π) := by
  obtain ⟨p,perm,chosen⟩ := vote D (S.point r)
  refine ⟨p,perm,?_⟩
  have total : tally (S.accepted r D p) + tally (fun i => ¬ S.accepted r D p i) =
      Fintype.card (S.Outside r) := by
    unfold tally
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
  change Fintype.card (S.Outside r) ≤ 3 * tally (S.accepted r D p) at chosen
  omega

end Sample
end MISR.Integration.Election
