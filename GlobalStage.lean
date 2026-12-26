module
public import GlobalCharge
@[expose] public section

/-!
Separate the new one-level invariant from any global hypothesis about the
version, the total number of assigned teeth or the cost of a history.
-/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153Proofs MISR.Cost
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k : ℕ}

def loss (T U : Fin (m k) → Finset ι) : ℕ :=
  ∑ v, ((T v).card - (U v).card)

/-- One scale of accounting. Reserve at most one extra version per newly
assigned input for native cuts, and charge geometric discards separately. -/
def Paid (T U : Fin (m k) → Finset ι) (assigned spines : ℕ) : Prop :=
  ∃ R : RoundStats (m k) (rounds (m k)), R.pending 0 ≤ assigned ∧
    loss T U ≤ sumLt R.charged (rounds (m k)) + m k * R.pending (rounds (m k)) +
      assigned + 64 * m k * spines

theorem Paid.bound {T U : Fin (m k) → Finset ι} {assigned spines : ℕ}
    (paid : Paid T U assigned spines) :
    loss T U ≤ 7 * assigned + 64 * m k * spines := by
  obtain ⟨R,start,cost⟩ := paid
  have six := (Destination.Native.stoppedSix R).trans (Nat.mul_le_mul_left 6 start)
  omega

/-- Only local obligations. The invariant can include geometric data, charts
and permission tables. Its threshold argument records the previous stop. -/
structure Local (B : Cell) (S : ι → Segment) (V : Finset ι) (k : ℕ) where
  inv : Level S B (m k) (s k) → ℕ → ℕ → (Fin (m k) → Finset ι) → Prop
  start : ∀ (h : Level S B (m k) (s k)) (d : ℕ), h.q = ⟨V,∅⟩ →
    Initial h.A h.book → gap k ≤ d → ∃ q, 1 ≤ q ∧ q ≤ c k ∧ inv h d q (fun _ => V)
  step : ∀ {g : Rules ι} {h t : Level S B (m k) (s k)} {e q T},
    Advance g MateRound.neutralPolicy h e t → t.A.M.Nonempty → gap k ≤ e →
    Stopped S B g (gap k * e) h.q → inv h (gap k * e) q T →
    ∃ r U, (∀ v, U v ⊆ T v) ∧ Paid T U (h.q.free.card - t.q.free.card) t.A.M.ncard ∧
      (∀ v, ∃ p : Drawing B S (U v) k v q t.A.M.ncard r e, p.level = t) ∧ inv t e r U

theorem loss_add {T U W : Fin (m k) → Finset ι} (sub : ∀ v, U v ⊆ T v)
    (sub' : ∀ v, W v ⊆ U v) : loss T W = loss T U + loss U W := by
  unfold loss
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have ht := Finset.card_le_card (sub v)
  have hu := Finset.card_le_card (sub' v)
  omega

theorem loaded {g : Rules ι} {h t : Level S B (m k) (s k)} {e : ℕ}
    (a : Advance g MateRound.neutralPolicy h e t) (he : 0 < e)
    (active : h.A.M.Nonempty ∨ ¬Stopped S B g e h.q) : t.A.M.Nonempty := by
  rcases active with ⟨x,hx⟩ | active
  · exact ⟨x,a.marks hx⟩
  rcases t.ready with init | ne
  · have sub : h.q.free ⊆ t.q.free := by
      intro x hx
      by_contra gone
      have mem : S x ∈ Rod.bar '' (t.A.D \ t.A.M) :=
        a.teeth.symm ▸ Or.inr (Set.mem_image_of_mem S ⟨hx,gone⟩)
      simp [init.rods] at mem
    have same : ∀ {u : State ι}, Relation.ReflTransGen (Step S B g e) h.q u →
        h.q.free ⊆ u.free → h.q = u := by
      intro u path
      induction path with
      | refl => exact fun _ => rfl
      | @tail mid last prev move ih =>
        intro subset
        have old : last.free ⊆ mid.free := by
          rcases move with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,eq⟩
          · exact Finset.sdiff_subset
          · have eq' := congrArg State.free eq
            simp only [flipState] at eq'
            rw [eq']
            exact Finset.sdiff_subset
        have eq := congrArg (fun q => q.free.card) (ih (subset.trans old))
        have bound := step_decreases move
        have ge := Finset.card_le_card subset
        omega
    exact (active ((same a.path sub).symm ▸ a.stop)).elim
  · exact ne

end MISR.Integration.Global
