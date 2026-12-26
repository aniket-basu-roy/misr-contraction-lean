module
public import SegmentComplete
@[expose] public section

/-! Keep the accuracy of the intermediate SegmentBound when restoring
generic coordinates. The endpoint extension incurs no deletion. -/

namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines
open Lax610153.Regions Lax610153.Ranking Lax610153.GroupSweep
open Lax610153.SegmentTrees Lax610153.SegmentDissection Lax610153Proofs

theorem quantitative (k : ℕ) (hk : 2 < k)
    {ι : Type} (B : Box ℝ) (size : proper B) (S : ι → Segment) (V : Finset ι)
    (h : Input S V B) :
    ∃ T ⊆ V, (1 - 1 / (64*(k:ℚ))) * (V.card:ℚ) ≤ (T.card:ℚ) ∧
      isolates S T (boxSet B) (budget k) := by
  have pos : 0 < k := by omega
  obtain ⟨_,hc,_,hK,room,scale,large⟩ := shadow_room pos
  have generic : SegmentBound ι B (1/(64*(k:ℚ))) (budget k) := by
    apply segment_bound_of_scales (by omega : 1 ≤ k) hc hK room scale large ι B size
    exact fun U D input => DeferredStep.scales (deferred k hk ι B size U D input) pos size input
  obtain ⟨U,input,contains⟩ := extend_endpoints h
  obtain ⟨T,sub,keep,L,leaf,tree,inj,inside⟩ := generic U V input
  exact ⟨T,sub,keep,L,leaf,tree,inj,fun i hi =>
    ⟨(inside i hi).1,(contains i (sub hi)).trans (inside i hi).2⟩⟩
end MISR.Integration.Global

namespace MISR.Statement
open MISR.Integration

theorem explicit_width (ε : ℝ) (hp : 0 < ε) :
    ∃ W : ℕ, W ≤ 2^(156545928 * max 3 ⌈1 / (64*ε)⌉₊) ∧
      ∀ {ι : Type} (A : Frame), proper A → ∀ (S : ι → Segment) (V : Finset ι),
        Input S V A → ∃ T ⊆ V, (1 - ε) * (V.card : ℝ) ≤ (T.card : ℝ) ∧
          ∃ (U : Set Region) (leaf : ι → Region), Tree W (box A) U ∧
            Set.InjOn leaf (T : Set ι) ∧
            ∀ i ∈ T, leaf i ∈ U ∧ points (S i) ⊆ interior (leaf i) := by
  let k := max 3 ⌈1 / (64*ε)⌉₊
  have hk : 2 < k := by unfold k; omega
  have high : 1 / (64*ε) ≤ (k:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have kp : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have enough : 1 / (64*(k:ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    exact ((div_le_iff₀ (by positivity)).mp high).trans_eq (by ac_rfl)
  refine ⟨budget k,budget_le k,?_⟩
  intro ι A size S V i
  obtain ⟨T,sub,keep,U,l,tr,inj,h⟩ := Global.quantitative k hk (Frame.pack A) size (send ∘ S) V
    ⟨i.1,i.2.1,i.2.2⟩
  have lift := (Rat.cast_le (K := ℝ)).mpr keep
  push_cast at lift
  exact ⟨T,sub,(mul_le_mul_of_nonneg_right (sub_le_sub_left enough _) (by positivity)).trans lift,
    U,l,trees.mpr tr,inj,h⟩
end MISR.Statement
