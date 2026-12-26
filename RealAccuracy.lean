module
public import Accuracy
@[expose] public section

namespace MISR.Integration
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open Lax610153.SegmentDissection Lax610153.SegmentTrees

def RealEpsilonDissection : Prop :=
  ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ W : ℕ, W ≤ 2^(C * ⌈1 / ε⌉₊) ∧
      ∀ {ι : Type} (B : Box ℝ), proper B → ∀ (S : ι → Segment) (V : Finset ι),
        Input S V B → ∃ T ⊆ V, (1 - ε) * (V.card : ℝ) ≤ (T.card : ℝ) ∧
          isolates S T (boxSet B) W

theorem real_of_linear (lin : LinearSegmentDissection) : RealEpsilonDissection := by
  obtain ⟨a,all⟩ := lin
  refine ⟨a*3,?_⟩
  intro ε pos _
  let t := ⌈1 / ε⌉₊
  have high : 1 / ε ≤ (t:ℝ) := Nat.le_ceil _
  have tp : (0:ℝ) < (t:ℝ) := lt_of_lt_of_le (by positivity) high
  have tpos : 0 < t := by exact_mod_cast tp
  obtain ⟨W,cap,good⟩ := all (t+2) (by omega)
  refine ⟨W,cap.trans (Nat.pow_le_pow_right (by decide) ?_),?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  intro ι B proper S V input
  obtain ⟨T,sub,keep,tree⟩ := good B proper S V input
  have p : (0:ℝ) < ((t+2:ℕ):ℝ) := by positivity
  have enough : 1 / ((t+2:ℕ):ℝ) ≤ ε := by
    rw [div_le_iff₀' p]
    exact (div_le_iff₀ pos).mp (high.trans (by push_cast; linarith))
  have keep' : (1 - 1 / ((t+2:ℕ):ℝ)) * (V.card:ℝ) ≤ (T.card:ℝ) := by
    have lift := (Rat.cast_le (K := ℝ)).mpr keep
    push_cast at lift ⊢
    exact lift
  exact ⟨T,sub,(mul_le_mul_of_nonneg_right (sub_le_sub_left enough _) (by positivity)).trans keep',tree⟩

end MISR.Integration
