module
public import CarveOmit
public import ResFirst
@[expose] public section
namespace MISR.Integration.Election
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Lax610153.Groups Lax610153.TimeRanges
open scoped Classical
variable {ι : Type}
variable {M N : ℕ} {J : Type} {mate : Tick → Option Tick} {L : ℕ → Destination.Space N mate}
open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic Destination.Native.Reseal

namespace Sample
variable {F : Family J ℝ M L} (X : Sample F ι) (r : Fin M)
    (d : DecisionData (F.plan completeReal r)) (π : List (F.plan completeReal r).Atom)
    (full : ∀ i, (F.pending i).FullLegs)
    {n : ℕ} (out : ℕ → Destination.Space n (F.round completeReal r full d π).next)
    (pk : (F.round completeReal r full d π).Packed
      ((F.round completeReal r full d π).table (F.displays completeReal r)) out)

def physical (i : ι) (w : Bool) := (F.pending (X.key i).1).pair.tip w (X.x i).val

theorem point_copy (i : X.Outside r) (w : Bool) :
    (X.point r i).tip w = X.physical i.val w := by
  have a : (X.point r i).atom.parent = X.key i.val ∧ (X.point r i).t = (X.x i.val).val :=
    (X.outside r i).choose_spec
  rw [((X.point r i).origin.2 w).1,a.1,a.2]
  rfl

include pk in
theorem ordinary_installed (i : X.Outside r) (win : X.accepted r d π i)
    (v : Fin M) (ok : ¬ X.ordinaryDrop r d π full v i.val) :
    (out v.val).Primitive (X.physical i.val false) (X.physical i.val true) := by
  rw [← X.point_copy r i false,← X.point_copy r i true]
  let R := F.round completeReal r full d π
  apply (R.after_decision _ out pk v (d.owns (X.point r i))).mpr
  refine ⟨win,?_⟩
  intro w hw
  cases w
  · exact ok (.inr (.inl ⟨i,rfl,win,hw⟩))
  · exact ok (.inr (.inr ⟨i,rfl,win,hw⟩))

include pk in
theorem interior_installed (i : ι) (yes : X.resolve r i)
    (v : Fin M) (ok : ¬ X.ordinaryDrop r d π full v i) :
    let R := F.round completeReal r full d π
    let U := F.displays completeReal r
    (out v.val).Primitive (X.physical i false) (X.physical i true) ∨
      ∃ j : Fin n, (out v.val).rows j = R.primitive v (X.key i) ∧
        (out v.val).cyclicWords j = R.table U v (X.key i) ∧
        ∃ D : Book M v.val ((out v.val).rows j), D.Native (out v.val) j ∧
          D.turn (X.physical i false,X.physical i true) ∧ R.Born U D ∧
          Nonempty (Destination.Native.Mount D) := by
  intro R U
  have both : Round.Both (B:=F.plan completeReal r) (X.key i) (X.x i).val := yes.2
  by_cases g : (F.pending (X.key i).1).InternalAt (X.key i).2 v
  · have keep : R.omitIndex (X.key i) ≠ v := fun bad => ok (.inl ⟨yes,bad⟩)
    obtain ⟨j,jr,jw,D,stored,graph,_,_,born,mt⟩ :=
      R.mounted_installed (X.key i) v g U out pk keep ⟨_,both false⟩
    refine .inr ⟨j,jr,jw,D,stored,?_,born,mt⟩
    rw [graph]
    exact ⟨_,false,both,rfl,rfl⟩
  · exact .inl ((R.after_interior _ out pk v both).mpr g)

theorem lost_pending (i : X.Outside r) (lost : ¬ X.accepted r d π i) :
    let R := F.round completeReal r full d π
    ∃ q : R.Loss, R.D.cell q.val (X.x i.val).val ∧
      ∀ w, (R.D.piece q.val).pair.tip w (X.x i.val).val = X.physical i.val w := by
  intro R
  let p := X.point r i
  have he : p.t = (X.x i.val).val := (X.outside r i).choose_spec.2
  refine ⟨⟨d.key p,(R.mem_losses _).mpr ⟨d.listed p,lost⟩⟩,?_,?_⟩
  · rw [← he]
    exact d.owns p
  · intro w
    rw [← he]
    exact X.point_copy r i w

end Sample
end MISR.Integration.Election
