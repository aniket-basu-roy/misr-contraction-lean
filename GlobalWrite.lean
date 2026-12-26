module
public import GlobalCounts
@[expose] public section

/-! The remaining local installation obligation and its consequences.
The frame, the pending arcs and the operative images have already been
constructed. The extra reservation is a partial function at birth. -/
namespace MISR.Integration.Global
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}
    {D : FrameData h} {A : Landing D t e}

structure Work (I : A.Images) (E : FrameData t) where
  lists : ℕ → ℕ
  pending : ℕ → ℕ
  beginLists : lists 0 ≤ m k * Destination.allowance k D.size t.A.M.ncard
  beginPending : pending 0 ≤ A.P.ids.length
  steps : ∀ i, i < rounds (m k) →
    Counts (m k) (lists i) (pending i) (lists (i+1)) (pending (i+1))
  finish : E.lists ≤ lists (rounds (m k))
  stats : RoundStats (m k) (rounds (m k))
  active : stats.pending 0 ≤ (h.q.free \ t.q.free).card
  skipped : Fin (m k) → Finset ι
  charge : (∑ v, (skipped v).card) ≤
    sumLt stats.charged (rounds (m k)) + m k * stats.pending (rounds (m k))
  reserve : ι → Option (Fin (m k))
  old : ∀ v f, Safe (I.atlas v) f → E.safe v f
  fresh : ∀ i ∈ h.q.free \ t.q.free, ∀ j, j.bar = S i →
    ∀ f, ActualEdge t.A t.book.R j f →
      ∀ a x, (A.P.pending a).pair.dom x → (A.P.pending a).pair.tip false x = f.1 →
        (A.P.pending a).pair.tip true x = f.2 →
        ∀ v, i ∉ skipped v → reserve i ≠ some v → E.safe v f

/-- This premise concerns only a single, already transferred layer with
the matching interval family produced by the panel construction. -/
def Installation (B : Cell) (S : ι → Segment) (k : ℕ) : Prop :=
  ∀ {g : Rules ι} {h t : Level S B (m k) (s k)} {e},
    Advance g MateRound.neutralPolicy h e t → t.A.M.Nonempty → gap k ≤ e →
    Stopped S B g (gap k * e) h.q →
    ∀ (D : FrameData h) (A : Landing D t e) (I : A.Images),
      ∃ E : FrameData t, Nonempty (Work I E)

namespace Work
variable {I : A.Images} {E : FrameData t} (W : Work I E)

include W in
theorem growth (hk : 0 < k) : E.size ≤ c k * (D.size + t.A.M.ncard) := by
  apply contraction_scale hk (Nat.le_refl _) (pad t) W.lists W.pending _ W.steps
  · have cost := E.count.trans (Nat.mul_le_mul_left _ W.finish)
    have room : pad t ≤ 2^(m k) * pad t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [Nat.mul_add,Nat.mul_add]
    exact (Nat.add_le_add room cost).trans (Nat.le_add_right _ _)
  · exact (Nat.add_le_add (Nat.add_le_add_left W.beginLists _) W.beginPending).trans
      (A.broad hk)

include W in
theorem surviving (adv : Advance g MateRound.neutralPolicy h e t)
    {v : Fin (m k)} {i : ι} (p : D.present v i) (ok : S i ∉ Rod.bar '' discarded t.A)
    (notSkipped : i ∉ W.skipped v)
    (notReserved : i ∈ h.q.free \ t.q.free → W.reserve i ≠ some v) :
    E.present v i := by
  rcases p with free | ⟨j,x,bar,actual,safe⟩
  · by_cases now : i ∈ t.q.free
    · exact .inl now
    have hit := Finset.mem_sdiff.mpr ⟨free,now⟩
    obtain ⟨j,f,bar,_,current,a,z,hz,l,r⟩ := A.born adv hit ok
    exact .inr ⟨j,f,bar,current,W.fresh i hit j bar f current a z hz l r v notSkipped
      (notReserved hit)⟩
  · have keep : j ∉ discarded t.A := fun bad => ok ⟨j,bad,bar⟩
    obtain ⟨f,current,sent⟩ := actual.transfer A.step adv.keeps adv.marks keep A.pr.bounded
    exact .inr ⟨j,f,bar,current,W.old v f (I.save v _ _ safe sent)⟩

include W in
theorem paid (hk : 0 < k) (input : Free S V B)
    (adv : Advance g MateRound.neutralPolicy h e t) (loaded : t.A.M.Nonempty)
    {T : Fin (m k) → Finset ι} (sub : ∀ v, T v ⊆ V)
    (old : ∀ v, ∀ i ∈ T v, D.present v i) :
    ∃ U, (∀ v, U v ⊆ T v) ∧ (∀ v, ∀ i ∈ U v, E.present v i) ∧
      Paid T U (h.q.free.card - t.q.free.card) t.A.M.ncard := by
  let U := fun v => (T v).filter (E.present v)
  have smaller : ∀ v, U v ⊆ T v := fun _ => Finset.filter_subset _ _
  refine ⟨U,smaller,fun _ _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  apply paid_of_causes hk input adv loaded sub smaller W.stats W.active W.skipped W.charge
    (fun i v => W.reserve i = some v)
    (fun _ _ _ _ a b => Option.some.inj (a.symm.trans b))
  intro v i hi gone
  by_contra! bad
  exact gone (Finset.mem_filter.mpr ⟨hi,W.surviving adv (old v i hi)
    bad.2.2 bad.1 bad.2.1⟩)

end Work
end MISR.Integration.Global
