module
public import PhasePartition
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {m n i s : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1} {T : Fin s → Set ℝ}
    {F : Lax610153.Walks.System} {M : Family s} {D : Set (Slice s)}

theorem pieces_le (T : Fin s → Set ℝ) :
    {W | (∃ j, T j = W) ∧ W.Nonempty}.ncard ≤ s := by
  have u : {W | (∃ j, T j = W) ∧ W.Nonempty} ⊆ Set.range T := fun _ h => h.1
  have f := Set.finite_range T
  apply (Set.ncard_le_ncard u f).trans
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ (α:=Fin s))).trans (by rw [Set.ncard_univ,Nat.card_fin])

theorem moving_phases (H : Mount a.book) (mv : Moving p) (reg : Regular p.1)
    (whole : wholePart p.1 p.2) :
    ∃ T : Fin s → Set ℝ, Partition p T ∧ H.Unsplit (p:=p) T ∧
      {W | (∃ j, T j = W) ∧ W.Nonempty}.ncard ≤ s ∧
      (∀ x y, piece p x y → (a.book.F (x,y) = false ∨ Authorized a.book (x,y)) →
        kept p T x y) ∧
      ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, kept p T e.1 e.2) → L.offer w := by
  obtain ⟨T,h,stay,save,_,lift⟩ := H.subdivision mv reg whole
  exact ⟨T,h,stay,pieces_le T,save,lift⟩

theorem choosePhase (H : Mount a.book) (reg : Regular p.1) (whole : wholePart p.1 p.2)
    (why : Moving p ∨ Gap F p) :
    ∃ T : Fin s → Set ℝ, Partition p T ∧ PhasePolicy F p a T := by
  by_cases gap : Gap F p
  · let j := p.1.shift
    let T (k : Fin s) : Set ℝ := if k = j then p.2 else ∅
    have tj : T j = p.2 := if_pos rfl
    refine ⟨T,⟨?_,?_,?_⟩,⟨?_,.inl gap⟩⟩
    · intro k
      unfold T
      split <;> simp
    · intro k
      unfold T
      split
      · exact whole.2.1
      · infer_instance
    · intro t ht
      refine ⟨j,by change t ∈ T j; rwa [tj],fun k hk => ?_⟩
      by_contra ne
      simp [T,ne] at hk
    · exact fun x y e _ => ⟨j,by rw [tj]; exact e⟩
  obtain ⟨T,h,_,_,save,lift⟩ := moving_phases (p:=p) H (why.resolve_right gap) reg whole
  exact ⟨T,h,fun x y e ok => save x y e (ok.resolve_left gap),.inr lift⟩

theorem phaseSplit (rows : Rows m i L M) (mounted : MountedRows rows)
    (reg : ∀ C ∈ M.rings, Regular C)
    (div : Division M.rings F D) (why : Classified F D) :
    ∃ Z, PhaseFitted rows div Z := by
  classical
  have ex (p : Slice s) (hp : p ∈ openedSet F D) :=
    choosePhase (p:=p) (F:=F) (a:=rows p.1 (div.parent p hp.1))
      (mounted _ (div.parent _ hp.1)).some (reg _ (div.parent _ hp.1))
      (div.whole _ hp.1) (why p hp)
  let T (p : Slice s) := if h : p ∈ openedSet F D then (ex p h).choose
    else fun _ : Fin s => (∅ : Set ℝ)
  have good (p : Slice s) (hp : p ∈ openedSet F D) :
      Partition p (T p) ∧ PhasePolicy F p (rows p.1 (div.parent _ hp.1)) (T p) := by
    rw [show T p = (ex p hp).choose from dif_pos hp]
    exact (ex p hp).choose_spec
  exact ⟨⟨T,fun p hp => (good p hp).1.1,fun p hp => (good p hp).1.2.1,
    fun p hp => (good p hp).1.2.2⟩,fun p hp => (good p hp).2⟩

end MISR.Integration.Destination.Native
