module
public import GlobalMarked
public import RenderStart
public import ResVote
@[expose] public section

/-! The dense case can use only the finite, marked identifiers throughout
its accounting. No safety test for an arbitrary second encoding of an
input, nor a tally over auxiliary coordinates, is needed. -/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open Destination Destination.Native Destination.Native.Render Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}
    {D : FrameData h} {A : Landing D t e}

structure FiniteWork (adv : Advance g MateRound.neutralPolicy h e t)
    (I : A.Images) (F : Stage t) where
  lists : ℕ → ℕ
  pending : ℕ → ℕ
  initial : lists 0 ≤ Plan.Round.total (m k) A.Y
  atoms : pending 0 ≤ A.P.ids.length
  steps : ∀ j, j < rounds (m k) →
    Counts (m k) (lists j) (pending j) (lists (j+1)) (pending (j+1))
  finalCount : Plan.Round.total (m k) F.L ≤ lists (rounds (m k))
  stats : RoundStats (m k) (rounds (m k))
  active : stats.pending 0 ≤ Fintype.card A.FreshId
  skipped : Fin (m k) → A.FreshId → Prop
  charge : (∑ v, Election.tally (skipped v)) ≤
    sumLt stats.charged (rounds (m k)) + m k * stats.pending (rounds (m k))
  reserve : A.FreshId → Option (Fin (m k))
  old : ∀ v f, (starting I).kept v f → F.kept v f
  fresh : ∀ i : A.FreshId, ∀ v, ¬ skipped v i → reserve i ≠ some v →
    F.kept v (A.hit adv i).pair

namespace FiniteWork
variable {adv : Advance g MateRound.neutralPolicy h e t}
    {I : A.Images} {F : Stage t} (w : FiniteWork adv I F)

/-- Extend the finite assignment back to global input indices. -/
noncomputable def native : NativeWork I F where
  lists := w.lists
  pending := w.pending
  initial := w.initial
  atoms := w.atoms
  steps := w.steps
  finalCount := w.finalCount
  stats := w.stats
  active := w.active.trans A.freshId_count
  skipped := fun v => (Finset.univ.filter (w.skipped v)).image Subtype.val
  charge := (Finset.sum_le_sum (fun v _ => Finset.card_image_le)).trans w.charge
  reserve := fun i => if hi : i ∈ A.freshIds then w.reserve ⟨i,hi⟩ else none
  old := fun v f old => w.old v f (starting_preserves I v f old)
  fresh := by
    intro i hi j bar f act _ _ _ _ _ v clear available
    obtain ⟨z,hz,eq⟩ := A.real_hit adv hi bar act
    subst i
    rw [← eq]
    refine w.fresh z v (fun skip => clear ?_) ?_
    · exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,skip⟩,rfl⟩
    · rw [dif_pos z.property] at available
      exact available

end FiniteWork

/-- A sufficient finite installation theorem. All fresh coordinates are
the actual sampled marks, and the contractor may choose its rendering. -/
def FiniteInstallation : Prop :=
  ∀ k, 2 < k → ∀ (ι : Type) (B : Cell), proper B →
    ∀ (S : ι → Segment) (V : Finset ι), Free S V B →
    ∀ {g : Rules ι} {h t : Level S B (m k) (s k)} {e}
      (adv : Advance g MateRound.neutralPolicy h e t), t.A.M.Nonempty → gap k ≤ e →
      Stopped S B g (gap k * e) h.q →
      ∀ (D : FrameData h) (A : Landing D t e), A.Prepared →
        e * t.A.M.ncard < 4 * m k * Fintype.card A.FreshId →
        ∃ I : A.Images, ∃ F : Stage t, Nonempty (FiniteWork adv I F)

theorem prepared_of_finite (make : FiniteInstallation) : PreparedInstallation := by
  intro k hk ι B size S V input g h t e adv load floor stop _ many D A p _
  have hit : e * t.A.M.ncard < 4 * m k * Fintype.card A.FreshId := by
    rw [A.births_eq] at many
    rw [Fintype.card_coe]
    exact many.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left))
  obtain ⟨I,F,⟨w⟩⟩ := make k hk ι B size S V input adv load floor stop D A p hit
  exact ⟨I,F.frame,⟨w.native.render⟩⟩

theorem real_of_finite (make : FiniteInstallation) : RealEpsilonDissection :=
  real_of_prepared (prepared_of_finite make)

end MISR.Integration.Global
