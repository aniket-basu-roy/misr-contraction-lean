module
public import GlobalFrame
public import RealAccuracy
@[expose] public section

/-! Conditional reduction to a local invariant at a single neutral advance.
This is not an existence proof for that invariant. -/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.SegmentTrees Lax610153.GroupSweep Lax610153.SegmentDissection
open Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k : ℕ}

theorem first_stop (S : ι → Segment) (B : Cell) (V : Finset ι) (g : Rules ι)
    (hk : 0 < k) :
    ∃ n : ℕ, Stopped S B g (gap k ^ (n+1)) ⟨V,∅⟩ ∧
      (0 < n → ¬Stopped S B g (gap k ^ n) ⟨V,∅⟩) := by
  have two : 2 ≤ gap k := le_trans (by decide) (gap_lower hk).2
  have someStop : ∃ n : ℕ, Stopped S B g (gap k ^ (n+1)) ⟨V,∅⟩ := by
    refine ⟨V.card,stopped_of_card_lt ?_⟩
    exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left two V.card).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))
  refine ⟨Nat.find someStop,Nat.find_spec someStop,?_⟩
  intro positive stop
  have pred := Nat.find_min someStop (show Nat.find someStop - 1 < Nat.find someStop by omega)
  rw [Nat.sub_add_cancel positive] at pred
  exact pred stop

theorem Local.scales (L : Local B S V k) (hk : 0 < k) (size : proper B)
    (input : Free S V B) : ScaleInput B S V k (c k) (K k) (gap k) := by
  let g : Rules ι := fun _ _ => ⟨∅,∅,1,zero_lt_one⟩
  obtain ⟨n,stop,prev⟩ := first_stop S B V g hk
  obtain ⟨_,hs,_⟩ := sizes hk
  obtain ⟨h,start,init⟩ := MateRound.initial_neutral_level size input (m k) (by omega : 0 < s k)
  have floor : gap k ≤ gap k ^ (n+1) := Nat.le_pow (Nat.succ_pos _)
  obtain ⟨q,one,cap,inv⟩ := L.start h _ start init floor
  obtain ⟨U,z,sub,price,charge,hist⟩ := L.powers hk g n h q (fun _ => V) inv
    (by rw [start]; exact stop) (fun pos => Or.inr (by rw [start]; exact prev pos))
  simp only [start,init.marks,Set.ncard_empty,Nat.mul_zero,Nat.add_zero] at price charge
  obtain ⟨v,small⟩ := choose hk sub (by omega)
  have hd : 0 < gap k ^ (n+1) := lt_of_lt_of_le (lt_of_lt_of_le (by decide) (gap_lower hk).2) floor
  exact ⟨_,sub v,small,_,q,z,one,cap,price,frame size input hd stop (sub v) hk,
    (hist v).scales hk (free_subset input (sub v)) (Finset.Subset.refl _) true⟩

def Closure : Prop :=
  ∀ k, 2 < k → ∀ (ι : Type) (B : Cell), proper B →
    ∀ (S : ι → Segment) (V : Finset ι), Free S V B → Nonempty (Local B S V k)

theorem linear (make : Closure) : LinearSegmentDissection := by
  refine linear_of_generic (W:=budget) (C:=1057*8712*17) (fun k _ => budget_le k) ?_
  intro k hk ι B size
  have pos : 0 < k := by omega
  obtain ⟨_,hc,_,hK,room,scale,large⟩ := shadow_room pos
  apply segment_bound_of_scales (by omega : 1 ≤ k) hc hK room scale large ι B size
  intro S V input
  obtain ⟨L⟩ := make k hk ι B size S V input
  exact L.scales pos size input

theorem real (make : Closure) : RealEpsilonDissection := real_of_linear (linear make)

end MISR.Integration.Global
