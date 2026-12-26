module
public import GlobalResult
@[expose] public section

/-!
One-step accounting for actual input indices. Discards are measured in
the new panel construction. Native charges can be reserved at assignment
even when the first crossing of a slice occurs much later.
-/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.Lines Lax610153Proofs MISR.Cost
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}

theorem panel_discard (input : Free S V B) (a : Advance g MateRound.neutralPolicy h e t)
    (loaded : t.A.M.Nonempty) :
    (V.filter fun i => S i ∈ Rod.bar '' discarded t.A).card ≤ 64 * t.A.M.ncard := by
  rcases a.result with ⟨rfl,initial⟩ | ⟨_,_,_,_,_,geom,_⟩
  · simp [initial.marks] at loaded
  obtain ⟨fin,count⟩ := discarded_count geom
  let D := V.filter fun i => S i ∈ Rod.bar '' discarded t.A
  have maps : Set.MapsTo S (D : Set ι) (Rod.bar '' discarded t.A) :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have inj : Set.InjOn S (D : Set ι) := by
    intro x hx y hy same
    by_contra ne
    have dis := input.separate (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 ne
    have hit : along (S x) (S x).lo ∈ points (S x) :=
      along_mem.mpr ⟨le_rfl,(S x).length_pos.le⟩
    exact Set.disjoint_left.mp dis hit (by change _ ∈ points (S y); rwa [← same])
  change D.card ≤ _
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard_of_injOn S maps inj (fin.image _)).trans
    ((Set.ncard_image_le fin).trans count)

theorem reserve_count (hk : 0 < k) (F : Finset ι) (P : ι → Fin (m k) → Prop)
    (single : ∀ i ∈ F, ∀ v w, P i v → P i w → v = w) :
    (∑ v, (F.filter fun i => P i v).card) ≤ F.card := by
  let f : ι → Fin (m k) := fun i =>
    if h : ∃ v, P i v then h.choose else ⟨0,by unfold m; omega⟩
  have eq (i : ι) (hi : i ∈ F) (v : Fin (m k)) (hit : P i v) : f i = v := by
    have ex : ∃ w, P i w := ⟨v,hit⟩
    unfold f
    rw [dif_pos ex]
    exact single i hi _ _ ex.choose_spec hit
  calc
    _ ≤ ∑ v : Fin (m k), (F.filter fun i => f i = v).card :=
      Finset.sum_le_sum fun v _ => Finset.card_le_card fun i hi =>
        let H := Finset.mem_filter.mp hi
        Finset.mem_filter.mpr ⟨H.1,eq i H.1 v H.2⟩
    _ = F.card := by simpa using Finset.sum_card_fiberwise_eq_card_filter F Finset.univ f

/-- The ordinary charge is for local omissions, common cuts, and the
unprocessed tail. A reserved birth residue is a separate term. -/
theorem paid_of_causes {T U : Fin (m k) → Finset ι}
    (hk : 0 < k) (input : Free S V B) (a : Advance g MateRound.neutralPolicy h e t)
    (loaded : t.A.M.Nonempty) (old : ∀ v, T v ⊆ V) (sub : ∀ v, U v ⊆ T v)
    (R : RoundStats (m k) (rounds (m k)))
    (start : R.pending 0 ≤ (h.q.free \ t.q.free).card)
    (omissions : Fin (m k) → Finset ι)
    (ordinary : (∑ v, (omissions v).card) ≤
      sumLt R.charged (rounds (m k)) + m k * R.pending (rounds (m k)))
    (P : ι → Fin (m k) → Prop)
    (single : ∀ i ∈ h.q.free \ t.q.free, ∀ v w, P i v → P i w → v = w)
    (cause : ∀ v, ∀ i ∈ T v, i ∉ U v →
      i ∈ omissions v ∨ (i ∈ h.q.free \ t.q.free ∧ P i v) ∨ S i ∈ Rod.bar '' discarded t.A) :
    Paid T U (h.q.free.card - t.q.free.card) t.A.M.ncard := by
  let F := h.q.free \ t.q.free
  let D := V.filter fun i => S i ∈ Rod.bar '' discarded t.A
  have card : F.card = h.q.free.card - t.q.free.card :=
    Finset.card_sdiff_of_subset (charge_level a).1
  refine ⟨R,start.trans_eq card,?_⟩
  calc
    _ ≤ ∑ v, ((omissions v).card + (F.filter fun i => P i v).card + D.card) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.card_sdiff_of_subset (sub v)]
      have incl : T v \ U v ⊆ (omissions v ∪ (F.filter fun i => P i v)) ∪ D := by
        intro i hi
        obtain ⟨mem,gone⟩ := Finset.mem_sdiff.mp hi
        rcases cause v i mem gone with om | res | disc
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ om)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr res))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨old v mem,disc⟩)
      exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,smul_eq_mul,← card]
      refine Nat.add_le_add (Nat.add_le_add ordinary (reserve_count hk F P single)) ?_
      rw [Nat.mul_comm 64, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (panel_discard input a loaded)

end MISR.Integration.Global
