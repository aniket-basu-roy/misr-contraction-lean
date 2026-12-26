module
public import ResVote
@[expose] public section
namespace MISR.Integration.Election
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Lax610153.Groups Lax610153.TimeRanges
open scoped Classical
variable {ι α : Type} [Fintype ι]
variable {M N : ℕ} {J : Type} {mate : Tick → Option Tick} {L : ℕ → Destination.Space N mate}
    {B : Plan J ℝ M L}


theorem average (pos : 0 < M) (P : Fin M → ι → Prop)
    (single : ∀ i a b, P a i → P b i → a = b) :
    ∃ a, M * tally (P a) ≤ Fintype.card ι := by
  by_contra! h
  have large := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty_iff.mpr (show Nonempty (Fin M) from ⟨⟨0,pos⟩⟩)) (fun a _ => h a)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,transpose] at large
  apply (Nat.not_le_of_gt large)
  apply Nat.mul_le_mul_left
  have step (i : ι) : (Finset.univ.filter (fun a => P a i)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      single i a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)

open MISR.Walk.Marked
variable {H : Pending ℝ M L} {q : Signature M N}

def struck (U : Treatment H q) (x : {x // H.cell q x}) (r : Fin M) :=
  match U with
  | .plain _ => False
  | .returning j A ts =>
    A.Cut completeReal ts r (H.coordinate j false x.val x.property)
      (H.coordinate j true x.val x.property)

theorem unique (U : Treatment H q) (x : {x // H.cell q x}) (mark : U.actual x)
    (a b : Fin M) (u : struck U x a) (v : struck U x b) : a = b := by
  cases U with
  | plain _ => contradiction
  | returning j A ts =>
    rcases A.charge_count completeReal ts (t:=x) mark with ⟨_,none⟩|⟨_,_,_,one⟩
    · exact (none a u).elim
    · exact (one a u).trans (one b v).symm

theorem classify (U : Treatment H q) (x : {x // H.cell q x}) (mark : U.actual x)
    (a : Fin M) (ok : ¬ struck U x a) :
    (∀ r, (U.localBatch completeReal a).reserve r x.val) ∨ U.survives completeReal a x := by
  cases U with
  | plain _ => exact .inr trivial
  | returning j A ts =>
    let l := H.coordinate j false x.val x.property
    let r := H.coordinate j true x.val x.property
    by_cases h : A.Touches completeReal ts a l r
    · have both := A.joint_inside completeReal ts a
        ((A.joint_iff completeReal ts a (t:=x) mark).mpr ⟨h,ok⟩)
      left
      intro dir
      rw [Treatment.reserve_iff]
      cases dir
      · exact ⟨x.property,both.1⟩
      · exact ⟨x.property,both.2⟩
    · exact .inr ⟨h,ok⟩

end MISR.Integration.Election
