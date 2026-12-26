module
public import GlobalDormant
public import RealPLLanding
@[expose] public section

/-! Immediate accounting for a fresh assignment. The old live edges are
retained via the transferred atlas, and the geometric reserve can absorb
a sparse assignment even if it contains actual pending pairs. -/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}
    {D : FrameData h} {A : Landing D t e} {T : Fin (m k) → Finset ι}

/-- The particular one-step bounds used in the geometric induction. -/
def BudgetStep (D : FrameData h) (t : Level S B (m k) (s k)) (e : ℕ)
    (T : Fin (m k) → Finset ι) : Prop :=
  ∃ (E : FrameData t) (U : Fin (m k) → Finset ι),
    E.size ≤ c k * (D.size + t.A.M.ncard) ∧
    (∀ v, U v ⊆ T v) ∧ (∀ v, ∀ i ∈ U v, E.present v i) ∧
    2 * loss T U ≤ 14 * (h.q.free.card - t.q.free.card) + e * t.A.M.ncard

theorem Work.step {I : A.Images} {E : FrameData t} (w : Work I E)
    (hk : 0 < k) (input : Free S V B)
    (adv : Advance g MateRound.neutralPolicy h e t) (loaded : t.A.M.Nonempty)
    (floor : gap k ≤ e) (incl : ∀ v, T v ⊆ V)
    (ok : ∀ v, ∀ i ∈ T v, D.present v i) : BudgetStep D t e T := by
  obtain ⟨U,sub,live,paid⟩ := w.paid hk input adv loaded incl ok
  refine ⟨E,U,w.growth hk,sub,live,?_⟩
  have d := paid.bound
  have room := Nat.mul_le_mul_right t.A.M.ncard ((reserve_room k).trans floor)
  rw [show 128 * m k = 2 * (64 * m k) by omega, Nat.mul_assoc 2] at room
  omega

namespace Landing.Images

variable (I : A.Images)

theorem growth (hk : 0 < k) : I.frame.size ≤ c k * (D.size + t.A.M.ncard) := by
  apply contraction_scale hk (Nat.zero_le _) (pad t) (fun _ => I.frame.lists)
    (fun _ => 0) _ (fun _ z => (Nat.not_lt_zero _ z).elim)
  · have room : pad t ≤ 2^(m k) * pad t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [Nat.add_zero,Nat.mul_add]
    exact Nat.add_le_add room I.frame.count
  · exact (Nat.add_le_add (Nat.add_le_add_left I.lists _) (Nat.zero_le _)).trans
      (A.broad hk)

theorem inherited (adv : Advance g MateRound.neutralPolicy h e t)
    {v : Fin (m k)} {i : ι} (p : D.present v i)
    (same : i ∉ h.q.free \ t.q.free) (keep : S i ∉ Rod.bar '' discarded t.A) :
    I.frame.present v i := by
  rcases p with free | ⟨j,x,bar,actual,safe⟩
  · exact .inl (Classical.byContradiction fun no => same (Finset.mem_sdiff.mpr ⟨free,no⟩))
  · have good : j ∉ discarded t.A := fun bad => keep ⟨j,bad,bar⟩
    obtain ⟨f,current,sent⟩ := actual.transfer A.step adv.keeps adv.marks good A.pr.bounded
    exact .inr ⟨j,f,bar,current,I.save v _ _ safe sent⟩

end Landing.Images

/-- Count each input only once, even on a simultaneous birth and panel discard. -/
noncomputable def exposed (h t : Level S B (m k) (s k)) (V : Finset ι) :=
  ((h.q.free \ t.q.free) ∩ V) ∪ (V.filter fun i => S i ∈ Rod.bar '' discarded t.A)

theorem exposed_card (input : Free S V B)
    (adv : Advance g MateRound.neutralPolicy h e t) (loaded : t.A.M.Nonempty) :
    (exposed h t V).card ≤ h.q.free.card - t.q.free.card + 64 * t.A.M.ncard := by
  have births : (h.q.free \ t.q.free).card = h.q.free.card - t.q.free.card :=
    Finset.card_sdiff_of_subset (charge_level adv).1
  unfold exposed
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_le_card Finset.inter_subset_left).trans_eq births)
    (panel_discard input adv loaded))

theorem immediate (I : A.Images) (hk : 0 < k)
    (adv : Advance g MateRound.neutralPolicy h e t) (incl : ∀ v, T v ⊆ V)
    (ok : ∀ v, ∀ i ∈ T v, D.present v i)
    (cheap : 2 * m k * (exposed h t V).card ≤
      14 * (h.q.free.card - t.q.free.card) + e * t.A.M.ncard) :
    BudgetStep D t e T := by
  let U := fun v => T v \ exposed h t V
  have sub : ∀ v, U v ⊆ T v := fun _ => Finset.sdiff_subset
  refine ⟨I.frame,U,I.growth hk,sub,?_,?_⟩
  · intro v i hi
    obtain ⟨was,notExposed⟩ := Finset.mem_sdiff.mp hi
    exact I.inherited adv (ok v i was)
      (fun p => notExposed (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨p,incl v was⟩)))
      (fun p => notExposed (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨incl v was,p⟩)))
  · have each (v : Fin (m k)) : (T v).card - (U v).card ≤ (exposed h t V).card := by
      rw [← Finset.card_sdiff_of_subset (sub v)]
      apply Finset.card_le_card
      intro i hit
      obtain ⟨was,lost⟩ := Finset.mem_sdiff.mp hit
      by_contra safe
      exact lost (Finset.mem_sdiff.mpr ⟨was,safe⟩)
    have all := Finset.sum_le_sum (s:=Finset.univ) fun v _ => each v
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
    rw [Nat.mul_assoc 2] at cheap
    exact (Nat.mul_le_mul_left 2 all).trans cheap

theorem sparse (input : Free S V B) (adv : Advance g MateRound.neutralPolicy h e t)
    (loaded : t.A.M.Nonempty) (floor : gap k ≤ e)
    (few : 4 * m k * (h.q.free.card - t.q.free.card) ≤ e * t.A.M.ncard) :
    2 * m k * (exposed h t V).card ≤
      14 * (h.q.free.card - t.q.free.card) + e * t.A.M.ncard := by
  have large : 256 * m k ≤ gap k := by
    unfold m gap gapFor
    exact Nat.le_trans (by omega : 256 * (16 * (64 * k)) ≤ (1057 * 8712) * k)
      (Nat.le_of_lt Nat.lt_two_pow_self)
  have room := Nat.mul_le_mul_right t.A.M.ncard (large.trans floor)
  refine (Nat.mul_le_mul_left (2 * m k) (exposed_card input adv loaded)).trans ?_
  rw [Nat.mul_add,← Nat.mul_assoc _ 64, Nat.mul_right_comm 2 _ 64,
    show 2 * 64 = 128 by decide, Nat.mul_assoc 128, Nat.mul_assoc 2]
  rw [Nat.mul_assoc 256] at room
  rw [Nat.mul_assoc 4] at few
  omega

end MISR.Integration.Global
