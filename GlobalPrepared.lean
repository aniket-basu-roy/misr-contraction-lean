module
public import GlobalReserve
@[expose] public section

/-!
Only prepared panel transports with many fresh, undiscarded actual inputs
need a contraction. The installation may choose the rendered atlas.
-/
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

noncomputable def births (h t : Level S B (m k) (s k)) (V : Finset ι) :=
  ((h.q.free \ t.q.free) ∩ V).filter fun i => S i ∉ Rod.bar '' discarded t.A

theorem demand_of_birth (A : Landing D t e)
    (adv : Advance g MateRound.neutralPolicy h e t) (some : (births h t V).Nonempty) :
    Demand A := by
  obtain ⟨i,hi⟩ := some
  obtain ⟨hit,ok⟩ := Finset.mem_filter.mp hi
  have live := (Finset.mem_inter.mp hit).1
  obtain ⟨j,f,bar,_,actual,key⟩ := A.born adv live ok
  exact ⟨i,live,j,bar,f,actual,key⟩

theorem exposure_split (input : Free S V B)
    (adv : Advance g MateRound.neutralPolicy h e t) (loaded : t.A.M.Nonempty) :
    (exposed h t V).card ≤ (births h t V).card + 64 * t.A.M.ncard := by
  let F := V.filter fun i => S i ∈ Rod.bar '' discarded t.A
  have split : exposed h t V ⊆ births h t V ∪ F := by
    intro i hi
    rcases Finset.mem_union.mp hi with new | disc
    · by_cases ok : S i ∈ Rod.bar '' discarded t.A
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp new).2,ok⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨new,ok⟩)
    · exact Finset.mem_union_right _ disc
  exact (Finset.card_le_card split).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (panel_discard input adv loaded) _))

/-- The threshold counts only genuine uncharged births. Arbitrarily many
auxiliary pairs can coexist with this inequality. -/
theorem sparse_births (input : Free S V B) (adv : Advance g MateRound.neutralPolicy h e t)
    (loaded : t.A.M.Nonempty) (floor : gap k ≤ e)
    (few : 4 * m k * (births h t V).card ≤ e * t.A.M.ncard) :
    2 * m k * (exposed h t V).card ≤ e * t.A.M.ncard := by
  have large : 256 * m k ≤ gap k := by
    unfold m gap gapFor
    exact Nat.le_trans (by omega : 256 * (16 * (64 * k)) ≤ (1057 * 8712) * k)
      (Nat.le_of_lt Nat.lt_two_pow_self)
  have room := Nat.mul_le_mul_right t.A.M.ncard (large.trans floor)
  refine (Nat.mul_le_mul_left (2 * m k) (exposure_split input adv loaded)).trans ?_
  rw [Nat.mul_add,← Nat.mul_assoc _ 64, Nat.mul_right_comm 2 _ 64,
    show 2 * 64 = 128 by decide, Nat.mul_assoc 128, Nat.mul_assoc 2]
  rw [Nat.mul_assoc 256] at room
  rw [Nat.mul_assoc 4] at few
  omega

/-- An explicit construction for sparse, possibly nonempty fresh assignments. -/
theorem immediate_births (hk : 0 < k) (input : Free S V B)
    (adv : Advance g MateRound.neutralPolicy h e t) (loaded : t.A.M.Nonempty)
    (floor : gap k ≤ e) (incl : ∀ v, T v ⊆ V)
    (ok : ∀ v, ∀ i ∈ T v, D.present v i)
    (few : 4 * m k * (births h t V).card ≤ e * t.A.M.ncard) :
    BudgetStep D t e T := by
  obtain ⟨A,_⟩ := Landing.arrive_prepared hk adv loaded D
  obtain ⟨I⟩ := A.images
  exact immediate I hk adv incl ok
    ((sparse_births input adv loaded floor few).trans (Nat.le_add_left _ _))

/-- The remaining premise uses the canonical atlas coordinates. The
existential quantifier lets the contractor choose a compatible rendering. -/
def PreparedStep (B : Cell) (S : ι → Segment) (V : Finset ι) (k : ℕ) : Prop :=
  ∀ {g : Rules ι} {h t : Level S B (m k) (s k)} {e},
    Advance g MateRound.neutralPolicy h e t → t.A.M.Nonempty → gap k ≤ e →
    Stopped S B g (gap k * e) h.q →
    14 * (h.q.free.card - t.q.free.card) + e * t.A.M.ncard < 2 * m k * (exposed h t V).card →
    e * t.A.M.ncard < 4 * m k * (births h t V).card →
    ∀ (D : FrameData h) (A : Landing D t e), A.Prepared → Demand A →
      ∃ I : A.Images, ∃ E : FrameData t, Nonempty (Work I E)

theorem PreparedStep.advance (write : PreparedStep B S V k) (hk : 0 < k)
    (input : Free S V B) (adv : Advance g MateRound.neutralPolicy h e t)
    (load : t.A.M.Nonempty) (floor : gap k ≤ e)
    (stop : Stopped S B g (gap k * e) h.q) (incl : ∀ v, T v ⊆ V)
    (ok : ∀ v, ∀ i ∈ T v, D.present v i) : BudgetStep D t e T := by
  obtain ⟨A,p⟩ := Landing.arrive_prepared hk adv load D
  by_cases cheap : 2 * m k * (exposed h t V).card ≤
      14 * (h.q.free.card - t.q.free.card) + e * t.A.M.ncard
  · obtain ⟨I⟩ := A.images
    exact immediate I hk adv incl ok cheap
  have many : e * t.A.M.ncard < 4 * m k * (births h t V).card := by
    apply lt_of_not_ge
    intro few
    exact cheap ((sparse_births input adv load floor few).trans (Nat.le_add_left _ _))
  have active : (births h t V).Nonempty := Finset.card_pos.mp (by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.mul_zero] at many
    exact (Nat.not_lt_zero _ many))
  obtain ⟨I,E,⟨w⟩⟩ := write adv load floor stop (lt_of_not_ge cheap) many D A p
    (demand_of_birth A adv active)
  exact w.step hk input adv load floor incl ok

end MISR.Integration.Global
