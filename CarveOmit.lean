module
public import ExtraElectRound
public import ResFirst
@[expose] public section
namespace MISR.Integration.Election
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Lax610153.Groups Lax610153.TimeRanges
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {M N : ℕ} {J : Type} {mate : Tick → Option Tick} {L : ℕ → Destination.Space N mate}

theorem by_ticket (e : ι → Prop) (σ : ι → Fin M) :
    ∑ v, tally (fun i => e i ∧ σ i = v) = tally e := by
  rw [transpose Finset.univ (fun v i => e i ∧ σ i = v)]
  unfold tally
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e i
  · simp only [if_pos h]
    have eq : (Finset.univ.filter fun v => e i ∧ σ i = v) = {σ i} := by ext; simp [h, eq_comm]
    simpa only [Finset.card_singleton,h,if_true] using congrArg Finset.card eq
  · simp [h]

theorem restrict_count (p : ι → Prop) [Fintype {i // p i}] (f : {i // p i} → Prop) :
    tally (fun i => ∃ u : {i // p i}, u.val = i ∧ f u) ≤ tally f := by
  unfold tally
  apply le_trans _ (Finset.card_image_le (f:=Subtype.val) (s:=Finset.univ.filter f))
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi
  obtain ⟨u,eq,h⟩ := hi.2
  exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,eq⟩

open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic Destination.Native.Reseal

namespace Sample
variable {F : Family J ℝ M L} (X : Sample F ι) (r : Fin M)
    (d : DecisionData (F.plan completeReal r)) (π : List (F.plan completeReal r).Atom)
    (full : ∀ i, (F.pending i).FullLegs)

def outsideDrop (w : Bool) (v : Fin M) (i : ι) :=
  ∃ u : X.Outside r, u.val = i ∧ (X.accepted r d π u ∧ d.omitAt (d.key (X.point r u)) w = v)

def ordinaryDrop (v : Fin M) (i : ι) :=
  (X.resolve r i ∧ (F.round completeReal r full d π).omitIndex (X.key i) = v) ∨
    X.outsideDrop r d π false v i ∨ X.outsideDrop r d π true v i

theorem drop_count :
    (∑ v, tally (X.ordinaryDrop r d π full v)) ≤ 2*(tally (X.resolve r) + tally (X.accepted r d π)) := by
  let w := fun i => (F.round completeReal r full d π).omitIndex (X.key i)
  have bound (a : Bool) : (∑ v, tally (X.outsideDrop r d π a v)) ≤ tally (X.accepted r d π) := by
    let send := fun i => d.omitAt (d.key (X.point r i)) a
    rw [← by_ticket (X.accepted r d π) send]
    exact Finset.sum_le_sum fun v _ => restrict_count _ (fun i => X.accepted r d π i ∧ send i = v)
  have sum (v : Fin M) :
      tally (X.ordinaryDrop r d π full v) ≤ tally (fun i => X.resolve r i ∧ w i = v) +
        (tally (X.outsideDrop r d π false v) + tally (X.outsideDrop r d π true v)) :=
    (tally_union (fun i => X.resolve r i ∧ w i = v)
      (fun i => X.outsideDrop r d π false v i ∨ X.outsideDrop r d π true v i)).trans
        (Nat.add_le_add_left (tally_union _ _) _)
  have s := Finset.sum_le_sum (s:=Finset.univ) fun v _ => sum v
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,by_ticket] at s
  have l := bound false
  have h := bound true
  omega

end Sample
end MISR.Integration.Election
