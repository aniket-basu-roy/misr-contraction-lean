module
public import GlobalPowers
@[expose] public section

/-! Pick the first active scale by minimizing the stopped threshold.
Horizontal depth at that threshold suffices for the root sweep. -/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Regions Lax610153.GroupSweep Lax610153.SegmentTrees
open Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V T : Finset ι} {k d : ℕ}

theorem stopped_depth {g : Rules ι} (size : proper B) (input : Free S V B)
    (hd : 0 < d) (stop : Stopped S B g d ⟨V,∅⟩) (sub : T ⊆ V) :
    Thin.Depth S T (d+2) := by
  intro x
  let axis : Segment := ⟨true,B.y.lo,B.y.hi,x,size.2⟩
  have count := after_threshold (initial_valid input) hd stop axis (by simp)
  refine le_trans (Finset.card_le_card ?_) count
  intro i hi
  obtain ⟨mem,hor,hx⟩ := Finset.mem_filter.mp hi
  have hit : (x,(S i).level) ∈ points (S i) := by
    rw [points,hor]
    exact ⟨hx,rfl⟩
  have inside := (input.inside i (sub mem) hit).2
  refine Finset.mem_filter.mpr ⟨sub mem,_,?_,hit⟩
  exact ⟨rfl,inside.1.le,inside.2.le⟩

theorem frame {g : Rules ι} (size : proper B) (input : Free S V B)
    (hd : 0 < d) (stop : Stopped S B g d ⟨V,∅⟩) (sub : T ⊆ V)
    (hk : 0 < k) : Packed B S T (K k) d {boxSet B} := by
  have hK : 8 ≤ K k := by
    have hg := (shadow_room hk).2.2.1
    have hz := (Z_large hk).2.1
    exact (show 8 ≤ groupSize k by omega).trans
      ((Nat.le_mul_of_pos_right _ (show 0 < Z k by omega)).trans (Nat.le_pow (by decide : 0 < 4)))
  have cap : d + 2 ≤ K k * d :=
    le_trans (by omega : d + 2 ≤ 8 * d) (Nat.mul_le_mul_right _ hK)
  have inside := (free_subset input sub).inside
  refine ⟨?_,?_,by simp,?_,?_⟩
  · intro P hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact Thin.frame_sweep size inside (stopped_depth size input hd stop sub) hK cap
  · intro P hp
    obtain rfl := Finset.mem_singleton.mp hp
    refine ⟨box_open_nonempty size,?_⟩
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  · intro P hp Q hq ne
    exact (ne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim
  · intro i hi
    refine ⟨boxSet B,Finset.mem_singleton_self _,?_⟩
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact inside i hi

theorem choose {U : Fin (m k) → Finset ι} (hk : 0 < k)
    (sub : ∀ v, U v ⊆ V) (cost : loss (fun _ => V) U ≤ 8 * V.card) :
    ∃ v, (1-1/(128*(k:ℚ)))*(V.card:ℚ) ≤ ((U v).card:ℚ) := by
  have pos : 0 < m k := by unfold m; omega
  let : Nonempty (Fin (m k)) := ⟨⟨0,pos⟩⟩
  have avg : (∑ v, 128*k * (V.card - (U v).card)) ≤ ∑ _ : Fin (m k), V.card := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul_left (128*k) cost).trans_eq (by
      rw [← Nat.mul_assoc,show 128*k*8 = m k by unfold m; omega])
  obtain ⟨v,_,hv⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  refine ⟨v,?_⟩
  have bound : (128:ℚ)*k * (V.card - ((U v).card:ℚ)) ≤ V.card := by
    rw [← Nat.cast_sub (Finset.card_le_card (sub v))]
    exact_mod_cast hv
  have kp : (0:ℚ) < k := by exact_mod_cast hk
  have small := (le_div_iff₀' (show (0:ℚ) < 128*k by positivity)).mpr bound
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  exact sub_le_comm.mp small

end MISR.Integration.Global
