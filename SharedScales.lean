module
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Sándor Kisfaludi-Bak's RectangleIndependentSet, Lax 610153,
commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f, files TrailIsolation.lean,
FastIsolation.lean and SegmentDissection.lean. The published Lean
formalizers are GPT-6.3 Astra and GPT-6.2 Sol.

Changes: eliminate the particular strip walk cap from the gluing proof.
Use a fixed family of local sweeps and a row recurrence. No geometric tree
or bound on total prefix losses is supplied as a hypothesis.
-/
public import Lax610153Proofs.GroupAdvance
public import Lax610153Proofs.GroupEdgeClose
public import Lax610153Proofs.RefinedTableCredit
public import Lax610153Proofs.ExtendEndpoints
@[expose] public section

namespace MISR.Integration

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.GroupSweep Lax610153.SegmentTrees
open Lax610153.SegmentDissection Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Box ℝ} {S : ι → Segment}
variable {V T : Finset ι} {F : Finset Region} {k c K L : ℕ}

/-- The descent records only scale-local sweeps. At threshold e the new
spine count is b and the new row count is r. The final index is the
remaining weighted spine charge. Each local packing covers the original
frame and locates all surviving segments, independently of prefix cuts.
The segments surviving the local charges can only decrease along the
sequence. Prefix deletions are handled separately by intersection. -/
inductive ScaleChain (B : Box ℝ) (S : ι → Segment) (c K L : ℕ) :
    Finset ι → Bool → ℕ → ℕ → ℕ → Prop
  | done {T : Finset ι} {first : Bool} {q : ℕ} :
      ScaleChain B S c K L T first L q 0
  | step {T U : Finset ι} {first : Bool} {e q r b z : ℕ} {G : Finset Region}
      (sub : U ⊆ T)
      (positive : first = true → 1 ≤ b)
      (growth : r ≤ c*(q+b))
      (count : G.card ≤ 2*r)
      (future : Packed B S U K e G)
      (localCost : (c^4)^2*(T.card-U.card) ≤ 2*c*(e*r))
      (tail : ScaleChain B S c K L U false e r z) :
      ScaleChain B S c K L T first (L*e) q (e*b+z)

/-- The geometric input still needed from a contraction history.
The set T is fixed across all scales after choosing a version. No RegionTree
or isolation claim occurs here. -/
def ScaleInput (B : Box ℝ) (S : ι → Segment) (V : Finset ι) (k c K L : ℕ) : Prop :=
  ∃ T ⊆ V, (1-1/(128*(k:ℚ)))*(V.card:ℚ) ≤ (T.card:ℚ) ∧
    ∃ d q z : ℕ, 1 ≤ q ∧ q ≤ c ∧ z ≤ 2*V.card ∧
      Packed B S T K d {boxSet B} ∧ ScaleChain B S c K L T true d q z

private theorem shrink_current {G a : ℕ} (cur : CurrentGroups B S T G F a) (sub : V ⊆ T) :
    CurrentGroups B S V G F a := by
  obtain ⟨H,O,M,st⟩ := cur
  exact ⟨H,O,M,st.tree,st.finite,fun i hi => st.located i (sub hi),
    st.mark,st.small,st.within,st.leaves⟩

private theorem charge_intersection {U : Finset ι} (incl : V ⊆ T) (sub : U ⊆ T) :
    V.card - (V ∩ U).card ≤ T.card - U.card := by
  have smaller : V ∩ U ⊆ V := Finset.inter_subset_left
  have diff : V \ (V ∩ U) ⊆ T \ U := by
    intro i hi
    obtain ⟨mem,away⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨incl mem,fun h => away (Finset.mem_inter.mpr ⟨mem,h⟩)⟩
  simpa only [Finset.card_sdiff_of_subset smaller,Finset.card_sdiff_of_subset sub] using
    Finset.card_le_card diff

set_option maxHeartbeats 1800000 in
/-- Combine the groups of one history with the actual partial tree.
The second inequality removes all initial credit. It is required only
at the root. Both inequalities pay for the *same* output family. -/
theorem glue_scales {d q z a : ℕ} {first : Bool} (size : proper B)
    (hc : 8 ≤ c) (hK : 1 ≤ K) (room : 8*K^2 ≤ L) (scale : (c^4)^4*K^2 ≤ L)
    (hist : ScaleChain B S c K L T first d q z)
    (incl : V ⊆ T) (input : Free S V B)
    (cur : CurrentGroups B S V (L^2) F a) (pack : Packed B S V K d F)
    (count : F.card ≤ 2*q) :
    ∃ U ⊆ V, isolates S U (boxSet B) (10^100*(L^2)^8) ∧
      (c^4)^2*(16*K^2)*(V.card-U.card) ≤ d*(16*K^2*c*q+a) + 16*K^2*c^4*z ∧
      ((first = true ∧ q ≤ c ∧ a = 0) →
        (c^4)^2*(16*K^2)*(V.card-U.card) ≤ 16*K^2*c^4*z) := by
  induction hist generalizing V F a with
  | done =>
    refine ⟨V,Finset.Subset.refl _,group_close size hK room input cur pack,?_⟩
    simp
  | @step T U first e q r b z G sub positive growth nextCount future localCost tail ih =>
    have inV : V ∩ U ⊆ V := Finset.inter_subset_left
    have inU : V ∩ U ⊆ U := Finset.inter_subset_right
    have shared := restrict_sweeps future inU
    have enough := room.trans (Nat.le_self_pow (by decide : 2 ≠ 0) L)
    obtain ⟨u,W,inBoth,mark,loss,cur'⟩ :=
      advance_groups size hK enough (shrink_current cur inV) (restrict_sweeps pack inV) shared
    have wV := Finset.Subset.trans inBoth inV
    have wU := Finset.Subset.trans inBoth inU
    obtain ⟨R,inW,iso,paid,_⟩ := ih wU (free_subset input wV)
      cur' (restrict_sweeps shared inBoth) nextCount
    have quota := mark.trans (Nat.add_le_add_left nextCount a)
    have memory := Nat.add_le_add_left (Nat.mul_le_mul_left (8*K^2)
      (Nat.add_le_add_right count u)) a
    have spent := (Nat.mul_le_mul_left ((c^4)^2) (charge_intersection incl sub)).trans localCost
    have bound : V.card - R.card ≤ W.card - R.card + (V.card - (V ∩ U).card) + K*(L*e)*u := by
      omega
    have multiplied := Nat.mul_le_mul_left ((c^4)^2*(16*K^2)) bound
    refine ⟨R,Finset.Subset.trans inW wV,iso,?_,?_⟩
    · exact multiplied.trans (fast_credit hc hK scale rfl quota memory growth spent paid)
    · rintro ⟨initial,small,zero⟩
      exact multiplied.trans (fast_credit_initial hc hK scale rfl quota memory growth
        (positive initial) small zero spent paid)

private theorem retain_budget {k c K M n u z : ℕ} (pos : 1 ≤ k)
    (hc : 256*k ≤ c) (hk : 1 ≤ K) (price : z ≤ 2*M)
    (loss : (c^4)^2*(16*K^2)*(n-u) ≤ 16*K^2*c^4*z)
    (sub : u ≤ n) (first : (1-1/(128*(k:ℚ)))*(M:ℚ) ≤ (n:ℚ)) :
    (1-1/(64*(k:ℚ)))*(M:ℚ) ≤ (u:ℚ) := by
  have pay : (c^4)^2*(n-u) ≤ c^4*(2*M) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*K^2 by positivity)
    rw [← Nat.mul_assoc, Nat.mul_comm (16*K^2), ← Nat.mul_assoc (16*K^2) (c^4)]
    exact loss.trans (Nat.mul_le_mul_left _ price)
  have r := fast_credit_loss pos hc pay
  rw [Nat.cast_sub sub] at r
  have h : (1:ℚ)/(64*k) = 2*(1/(128*k)) := by
    have kp : (0:ℚ) < k := by exact_mod_cast (show 0 < k from pos)
    field_simp
    ring
  rw [h]
  linarith

/-- This uses the upstream predicate at the tolerance expected by the
weighted reduction. L, c, K need not be the original large budgets. -/
theorem segment_bound_of_scales {k c K L : ℕ}
    (hk : 1 ≤ k) (hc : 256*k ≤ c) (hK : 1 ≤ K)
    (room : 8*K^2 ≤ L) (scale : (c^4)^4*K^2 ≤ L) (large : 10^100 ≤ L)
    (ι : Type) (B : Box ℝ) (size : proper B)
    (hyp : ∀ (S : ι → Segment) (V : Finset ι), Free S V B → ScaleInput B S V k c K L) :
    SegmentBound ι B (1/(64*(k:ℚ))) (L^17) := by
  intro S V input
  obtain ⟨T,sub,first,d,q,z,hq,small,price,pack,hist⟩ := hyp S V input
  have enough : 8 ≤ L^2 := ((by decide : 8 ≤ 10^100).trans large).trans (Nat.le_pow (by decide))
  have initial := free_subset input sub
  have count : ({boxSet B} : Finset Region).card ≤ 2*q := by rw [Finset.card_singleton]; omega
  obtain ⟨U,subU,iso,_,paid⟩ := glue_scales size (by omega) hK room scale hist
    (Finset.Subset.refl _) initial (group_start size initial enough) pack count
  have budget : 10^100*(L^2)^8 ≤ L^17 := by
    apply (Nat.mul_le_mul_right ((L^2)^8) large).trans
    rw [← pow_mul,← pow_succ']
  exact ⟨U,Finset.Subset.trans subU sub,
    retain_budget hk hc hK price (paid ⟨rfl,small,rfl⟩) (Finset.card_le_card subU) first,
    widen_isolation iso budget⟩

/-- The target is KB's SegmentDissectionLemma with the logarithmic
factor removed. One C works for every k, and the budget is independent
of the index type, input, and frame. -/
def LinearSegmentDissection : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 < k →
    ∃ W : ℕ, W ≤ 2 ^ (C*k) ∧
      ∀ {ι : Type} (B : Box ℝ), proper B → ∀ (S : ι → Segment) (V : Finset ι),
        Input S V B → ∃ T ⊆ V, (1 - 1 / (k : ℚ)) * (V.card : ℚ) ≤ (T.card : ℚ) ∧
          isolates S T (boxSet B) W

/-- Restore ties of endpoint coordinates. The selection and every leaf
of the tree are retained. -/
theorem linear_of_generic {C : ℕ} {W : ℕ → ℕ}
    (bounds : ∀ k, 2 < k → W k ≤ 2^(C*k))
    (generic : ∀ (k : ℕ), 2 < k → ∀ (ι : Type) (B : Box ℝ), proper B →
      SegmentBound ι B (1/(64*(k:ℚ))) (W k)) : LinearSegmentDissection := by
  refine ⟨C,fun k hk => ⟨W k,bounds k hk,?_⟩⟩
  intro ι B frame S V h
  obtain ⟨U,input,extendsAll⟩ := extend_endpoints h
  obtain ⟨T,sub,kept,L,leaf,tree,inj,inside⟩ := generic k hk ι B frame U V input
  refine ⟨T,sub,?_,L,leaf,tree,inj,fun i hi =>
    ⟨(inside i hi).1,(extendsAll i (sub hi)).trans (inside i hi).2⟩⟩
  have pos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (one_div_le_one_div_of_le pos (by linarith : (k : ℚ) ≤ 64*k)) _)
    (by positivity)).trans kept

end MISR.Integration
