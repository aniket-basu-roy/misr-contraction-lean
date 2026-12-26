module
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Sándor Kisfaludi-Bak's RectangleIndependentSet, Lax 610153,
commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f, FastLift.lean and
FastLiftParameters.lean. The published Lean formalizers are GPT-6.3 Astra
and GPT-6.2 Sol.

Changes: use the proved synchronized segment bound, its smaller scale gap
and the corresponding disk width. Shift the reciprocal accuracy index by
two to cover all positive parameters. The weighted selection, direction
choice, local cuts and disk recursion are the upstream theorems.
-/
public import Root
public import Lax610153Proofs.FastLift
@[expose] public section

namespace MISR.Integration.Weighted
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.SegmentTrees Lax610153Proofs
open Lax610153.Dissection (GridDissectionBound DissectionBound)
open Lax263307.WeightedIndependentSet
open scoped Classical

/-- Free inputs for the weighted-copy argument have distinct supports.
The two projection conditions handle the two orientations separately. -/
theorem segments (r : ℕ) (hr : 2 < r) (ι : Type) (B : Box ℝ) (size : proper B) :
    SegmentBound ι B (1 / (64*(r:ℚ))) (budget r) := by
  intro S V free
  apply Global.quantitative r hr B size S V
  refine ⟨free.inside,free.separate,?_⟩
  rintro i hi j hj ne ⟨vertical,level⟩
  cases e : (S i).vertical with
  | false =>
    have dis := Set.disjoint_left.mp (free.distinctY hi hj ne)
    exact dis (a:=(S i).level)
      (by simp [heights,e]) (by simp [heights,vertical,e,level])
  | true =>
    have dis := Set.disjoint_left.mp (free.distinctX hi hj ne)
    exact dis (a:=(S i).level)
      (by simp [heights,turn,e]) (by simp [heights,turn,vertical,e,level])

/-- Widening the error tolerance keeps the very same comparison tree. -/
theorem weaken {ε δ : ℚ} {W : ℕ} (b : GridDissectionBound ε W) (h : ε ≤ δ) :
    GridDissectionBound δ W := by
  intro n R properR w nn F fr S ind
  obtain ⟨T,sub,kept,tree⟩ := b R properR w nn F fr S ind
  have nonneg : 0 ≤ weight w S := Finset.sum_nonneg (fun i _ => nn i)
  exact ⟨T,sub,(mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) nonneg).trans kept,tree⟩

/-- With the actual quadratic run count, the width absorbs the cost of
protecting shells even when the segment budget is padded to L^17. -/
theorem lift_width (k : ℕ) (pos : 0 < k) (t : ℕ) (ht : t ≤ 2048*(Nat.log 2 k + 1)) :
    let B := ((budget k)+3)^2+1
    300000 * (B + 100*B*t*k)^2 ≤ width k := by
  obtain ⟨hk,hbig⟩ := gap_lower pos
  let L := gap k
  let a := budget k
  let B := (a+3)^2+1
  let d := 1+100*(t*k)
  have ha : 3 ≤ a := (by omega : 3 ≤ L).trans (Nat.le_pow (by decide : 0 < 17))
  have large : 1 ≤ L := by omega
  have logLe : Nat.log 2 k + 1 ≤ 2*k := by have := Nat.log_le_self 2 k; omega
  have tLe : t ≤ L^2 := calc
    t ≤ 2048*(2*k) := ht.trans (Nat.mul_le_mul_left _ logLe)
    _ = 4096*k := by rw [← Nat.mul_assoc]
    _ ≤ L*L := Nat.mul_le_mul (by omega) hk
    _ = L^2 := (pow_two _).symm
  have tk : t*k ≤ L^3 := calc
    t*k ≤ L^2*L := Nat.mul_le_mul tLe hk
    _ = L^3 := (pow_succ _ _).symm
  have hB : B ≤ L^35 := calc
    B ≤ (2*a)^2+1 := Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 2) _
    _ ≤ 5*a^2 := by
      have one : 1 ≤ a^2 := pow_pos (by omega : 0 < a) _
      rw [mul_pow, show (2:ℕ)^2 = 4 by decide]
      omega
    _ ≤ L*L^34 := Nat.mul_le_mul (by omega) (by change (L^17)^2 ≤ L^34; rw [← pow_mul])
    _ = L^35 := (pow_succ' _ _).symm
  have hd : d ≤ L^4 := calc
    d ≤ 101*L^3 := by
      have le := Nat.mul_le_mul_left 100 tk
      have one : 1 ≤ L^3 := pow_pos (show 0 < L from large) _
      unfold d
      omega
    _ ≤ L*L^3 := Nat.mul_le_mul_right _ (by omega)
    _ = L^4 := (pow_succ' _ _).symm
  change 300000 * (B+100*B*t*k)^2 ≤ L^130
  calc
    _ = 300000 * (B*d)^2 := by unfold d; ring
    _ ≤ L*(L^35 * L^4)^2 := Nat.mul_le_mul hbig (Nat.pow_le_pow_left (Nat.mul_le_mul hB hd) 2)
    _ = L^79 := by rw [← pow_add, ← pow_mul, ← pow_succ']
    _ ≤ L^130 := Nat.pow_le_pow_right large (by decide)


open Lax610153.Shells Lax610153.PreparedShells Lax610153.ShellWindows
open Lax610153.DiskCuts Lax610153.DynamicProgram

/-- Select weighted representatives after choosing the common directions.
Only the segment tree's boundary budget changes in this step. -/
theorem representatives {n : ℕ} {R : Fin n → Box ℕ} {V : Family n}
    {F : Region} {Q : Fin n → Box ℝ} (r : ℕ) (hr : 2 < r) (h : ShellFamily R V F Q)
    (w : Fin n → ℚ) (pos : ∀ i ∈ V, 0 < w i) (fr : IsFrame R F) :
    ∃ t k b T E, t ≤ 2048*(Nat.log 2 r + 1) ∧
      Prepared h w (1 / (64*(r:ℚ))) (budget r) t k b T E := by
  have trees (b : Fin n → Bool) : ∃ T ⊆ V,
      (1 - 1/(64*(r:ℚ))) * (∑ i ∈ V, w i) ≤ ∑ i ∈ T, w i ∧
      isolates (fun i => central (Q i) (h.size i) (b i)) T F (budget r) := by
    obtain ⟨⟨B,properB,rfl⟩,_⟩ := fr
    exact weighted_segments properB (free_representatives h b) w (fun i hi => (pos i hi).le)
      (segments r hr _ B properB)
  obtain ⟨t,ht,le,tail⟩ := window_scale r (by omega)
  obtain ⟨k,hk⟩ := dyadic_classes w
  have dy := fun i hi => hk i (pos i hi)
  let eps := 1 / (64*(r:ℚ))
  have tail' : 8 * (t:ℝ)^2 * Real.exp (-(t:ℝ)/8) ≤ (eps:ℝ) := by
    unfold eps
    push_cast
    exact tail
  obtain ⟨b,small⟩ := choose_directions V Q w k dy t (by omega) eps tail'
  obtain ⟨T,sub,kept,tree⟩ := trees b
  let A := exceptional Q V t k b
  have incl : A ⊆ V := exceptional_subset _ _ _ _ _
  refine ⟨t,k,b,T,(V \ T) ∪ A,le,dy,ht,sub,tree,kept,rfl,
    Finset.union_subset Finset.sdiff_subset incl,?_⟩
  have overlap : 0 ≤ ∑ i ∈ (V \ T) ∩ A, w i :=
    Finset.sum_nonneg fun i hi => (pos i (incl (Finset.mem_inter.mp hi).2)).le
  have u : (∑ i ∈ (V \ T) ∪ A, w i) + (∑ i ∈ (V \ T) ∩ A, w i) =
      (∑ i ∈ V \ T, w i) + ∑ i ∈ A, w i := Finset.sum_union_inter
  have parts := Finset.sum_sdiff sub (f := w)
  change (∑ i ∈ A, w i) ≤ 1 / (64*(r:ℚ)) * ∑ i ∈ V, w i at small
  linarith only [u,overlap,small,kept,parts]

/-- The disk recursion retains its error allowance at the new budget. -/
theorem grid_exact (r : ℕ) (hr : 2 < r) :
    GridDissectionBound (1 / (r : ℚ)) (width r) := by
  have positive : 0 < r := by omega
  intro n R properR w nn F fr S ind
  let V := S.filter fun i => 0 < w i
  have sub : V ⊆ S := Finset.filter_subset _ _
  have pos : ∀ i ∈ V, 0 < w i := fun _ hi => (Finset.mem_filter.mp hi).2
  have same : (∑ i ∈ V, w i) = ∑ i ∈ S, w i := by
    apply Finset.sum_subset sub
    intro i hi miss
    exact le_antisymm (le_of_not_gt (fun lt => miss (Finset.mem_filter.mpr ⟨hi,lt⟩))) (nn i)
  have independent : (graph R).IsIndepSet V :=
    fun i hi j hj ne => ind (sub hi) (sub hj) ne
  have shells : ∃ Q, ShellFamily R V F Q := by
    obtain ⟨⟨B,size,rfl⟩,inside⟩ := fr
    exact make_shells size properR inside independent
  obtain ⟨Q,h⟩ := shells
  obtain ⟨t,k,b,T,E,small,p⟩ := representatives r hr h w pos fr
  let P := budget r
  let B := (P+3)^2+1
  have localStep := fast_local_cuts properR h b T P (100*B*t*r) p.tree
  obtain ⟨Z,within,tree,paid⟩ := disk_recursion properR fr p nn positive localStep
  refine ⟨Z,within.trans sub,?_,widen_rectangle_tree tree (lift_width r positive t small)⟩
  have total := allowance_bound w V E r positive p.loss p.sub
  change (1 - 1 / (r:ℚ)) * (∑ i ∈ S, w i) ≤ ∑ i ∈ Z, w i
  rw [← same]
  linarith only [paid,total]

/-- Weighted ranked-grid dissection for every positive reciprocal index. -/
theorem grid (k : ℕ) (hk : 0 < k) :
    GridDissectionBound (1 / (k:ℚ)) (MISR.Integration.width (k+2)) := by
  apply weaken (grid_exact (k+2) (by omega))
  exact one_div_le_one_div_of_le (by exact_mod_cast hk)
    (Nat.cast_le.mpr (Nat.le_add_right k 2))

/-- Both ranking conventions reduce to the same positive grid theorem. -/
theorem ranked (k : ℕ) (hk : 0 < k) :
    DissectionBound (1 / (k:ℚ)) (MISR.Integration.width (k+2)) := by
  intro n a R properR
  exact grid k hk (rankBox a R) (rank_proper a R properR)

end MISR.Integration.Weighted
