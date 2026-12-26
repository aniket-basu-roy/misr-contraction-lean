module
/-
SPDX-License-Identifier: Apache-2.0

The single-step charge is adapted from Sándor Kisfaludi-Bak's
RectangleIndependentSet, proof module DyadicHistory.lean, Lax 610153
(commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f), formalized by
GPT-6.3 Astra and GPT-6.2 Sol. We need the charge independently of the old
dyadic schedule, for a variable-gap induction on neutral advances.
-/
public import PhaseResult
public import Dissection
public import Lax610153Proofs.MatePolicy
public import Lax610153Proofs.InitialContacts
public import Lax610153Proofs.TrailRods
public import Lax610153Proofs.AxisCross
@[expose] public section

namespace MISR.Integration.Global
open Lax610153Proofs
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Predecessor Lax610153.Versions Lax610153.Levels
open Lax610153.StripSchedule Lax610153.Rotate Lax610153.Lines

open scoped Classical

variable {ι α : Type} [DecidableEq ι] [LinearOrder α]
variable {S : ι → Segment} {B : Cell} {g : Rules ι} {m s d : ℕ}
variable {policy : Policy S B m s α} {q q' : State ι}

omit [LinearOrder α] in
private theorem draw_supports {G : Choice} (move : Draw S B G d q q') :
    ∃ axis : Segment, q'.free ⊆ q.free ∧ ∀ p ∈ q'.combs,
      p ∈ q.combs ∨ p ∈ points axis ∨ ∃ j ∈ q.free, j ∉ q'.free ∧ p ∈ points (S j) := by
  obtain ⟨l, u, y, adm, _, rfl⟩ := move
  refine ⟨spine l u y adm.length_pos, Finset.sdiff_subset, ?_⟩
  intro p hp
  change p ∈ (q.combs ∪ points (spine l u y adm.length_pos)) ∪
    ⋃ j ∈ crossings S q.free l u y, points (S j) at hp
  rcases hp with (old | axis) | tooth
  · exact Or.inl old
  · exact Or.inr (Or.inl axis)
  · obtain ⟨j, hj, hit⟩ := Set.mem_iUnion₂.mp tooth
    exact Or.inr (Or.inr ⟨j, (mem_crossings.mp hj).1, fun notFree => (Finset.mem_sdiff.mp notFree).2 hj, hit⟩)

omit [LinearOrder α] in
private theorem step_supports (move : Step S B g d q q') :
    ∃ axis : Segment, q'.free ⊆ q.free ∧ ∀ p ∈ q'.combs,
      p ∈ q.combs ∨ p ∈ points axis ∨ ∃ j ∈ q.free, j ∉ q'.free ∧ p ∈ points (S j) := by
  rcases move with move | move
  · exact draw_supports move
  · obtain ⟨a, keeps, covered⟩ := draw_supports move
    refine ⟨turn a, keeps, ?_⟩
    intro p hp
    have flipped : p.swap ∈ (flipState q').combs := by simpa [flipState] using hp
    rcases covered _ flipped with old | axis | ⟨j, hj, gone, tooth⟩
    · exact Or.inl (by simpa [flipState] using old)
    · exact Or.inr (Or.inl ((turn_points _ _).mpr axis))
    · exact Or.inr (Or.inr ⟨j, hj, gone, (turn_points _ _).mp tooth⟩)

omit [LinearOrder α] in
private theorem path_supports (path : Relation.ReflTransGen (Step S B g d) q q') :
    ∃ axes : Finset Segment, q'.free ⊆ q.free ∧
      d * axes.card + q'.free.card ≤ q.free.card ∧
      ∀ p ∈ q'.combs, p ∈ q.combs ∨ (∃ a ∈ axes, p ∈ points a) ∨
        ∃ j ∈ q.free, j ∉ q'.free ∧ p ∈ points (S j) := by
  induction path with
  | refl => exact ⟨∅, Finset.Subset.refl _, by simp, fun _ hp => Or.inl hp⟩
  | @tail mid last previous step ih =>
    obtain ⟨axes, keeps, budget, covered⟩ := ih
    obtain ⟨a, keeps', covered'⟩ := step_supports step
    refine ⟨insert a axes, keeps'.trans keeps, ?_, ?_⟩
    · have used := step_decreases step
      calc
        _ ≤ d * (axes.card + 1) + last.free.card :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.card_insert_le _ _)) _
        _ ≤ _ := by rw [Nat.mul_add, Nat.mul_one]; omega
    · intro p hp
      rcases covered' p hp with before | axis | ⟨j, hj, gone, hit⟩
      · rcases covered p before with old | ⟨a', ha', hit⟩ | ⟨j, hj, gone, hit⟩
        · exact Or.inl old
        · exact Or.inr (Or.inl ⟨a', Finset.mem_insert_of_mem ha', hit⟩)
        · exact Or.inr (Or.inr ⟨j, hj, fun h => gone (keeps' h), hit⟩)
      · exact Or.inr (Or.inl ⟨a, Finset.mem_insert_self _ _, axis⟩)
      · exact Or.inr (Or.inr ⟨j, keeps hj, gone, hit⟩)

private theorem support_in_finite_cover {a : Segment} {axes : Set Segment} (finite : axes.Finite)
    (covered : ∀ p ∈ points a, ∃ t ∈ axes, p ∈ points t) : ∃ t ∈ axes, onLine a t := by
  obtain ⟨x, hx, avoid⟩ := (Set.Ioo_infinite a.length_pos).exists_notMem_finite
    (finite.image Segment.level)
  obtain ⟨t, ht, hit⟩ := covered (along a x) (along_mem.mpr ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨y, _, eq⟩ := on_rod hit
  exact ⟨t, ht, (along_cross eq.symm).resolve_right
    (fun he => avoid ⟨t, ht, he.symm⟩)⟩

private theorem same_support_rod {D : Set Rod} (diag : Diagram B D) {a b : Rod}
    (ha : a ∈ D) (hb : b ∈ D) (same : onLine a.bar b.bar) : a = b := by
  by_contra ne
  exact no_parallel (diag.generic a ha b hb ne) same.1.symm 0 0
    (by simp [along, same.1, same.2])

/-- At a threshold each new recorded spine is charged to a genuine comb
insertion in the state's path. Old rods and new teeth are excluded by
their identities in the final drawing. -/
theorem advance_spine_charge {first next : Level S B m s}
    (advance : Advance g policy first d next) :
    d * (next.A.M.ncard - first.A.M.ncard) + next.q.free.card ≤ first.q.free.card := by
  obtain ⟨axes, _, budget, covered⟩ := path_supports advance.path
  let consumed := (first.q.free : Set ι) \ (next.q.free : Set ι)
  let supports : Set Segment := (Rod.bar '' first.A.D ∪ (axes : Set Segment)) ∪ S '' consumed
  have finiteConsumed : consumed.Finite := first.q.free.finite_toSet.subset Set.sdiff_subset
  have finite : supports.Finite :=
    ((first.A.plan.diagram.finite.image Rod.bar).union axes.finite_toSet).union
      (finiteConsumed.image S)
  have cover (i : Rod) (hi : i ∈ next.A.D) (p : Point) (hp : p ∈ points i.bar) :
      ∃ t ∈ supports, p ∈ points t := by
    have hcomb : p ∈ next.q.combs :=
      next.recorded.exactUnion ▸ Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩
    rcases covered p hcomb with old | ⟨a, ha, hit⟩ | ⟨j, hj, gone, hit⟩
    · obtain ⟨t, ht, hit⟩ := Set.mem_iUnion₂.mp (first.recorded.exactUnion.symm ▸ old)
      exact ⟨t.bar, Or.inl (Or.inl ⟨t, ht, rfl⟩), hit⟩
    · exact ⟨a, Or.inl (Or.inr ha), hit⟩
    · exact ⟨S j, Or.inr ⟨j, ⟨hj, gone⟩, rfl⟩, hit⟩
  let code (a : Segment) := (a.vertical, a.level)
  let line (i : Rod) := code i.bar
  have charge : Set.MapsTo line (next.A.M \ first.A.M) (code '' (axes : Set Segment)) := by
    intro i hi
    have inD := next.A.plan.spines.sub hi.1
    obtain ⟨t, (⟨j, hj, rfl⟩ | ha) | ⟨j, hj, rfl⟩, same⟩ :=
      support_in_finite_cover finite (cover i inD)
    · have identity := same_support_rod next.A.plan.diagram inD (advance.keeps hj) same
      by_cases hm : j ∈ first.A.M
      · exact (hi.2 (identity.symm ▸ hm)).elim
      · have old := advance_assigned advance (show j ∈ first.A.D \ first.A.M from ⟨hj, hm⟩)
        exact (old.2 (identity ▸ hi.1)).elim
    · exact ⟨t, ha, Prod.ext same.1 same.2⟩
    · have tooth : S j ∈ Rod.bar '' (next.A.D \ next.A.M) :=
        advance.teeth.symm ▸ Or.inr (Set.mem_image_of_mem S hj)
      obtain ⟨k, hk, eq⟩ := tooth
      rw [← eq] at same
      have identity := same_support_rod next.A.plan.diagram inD hk.1 same
      exact (hk.2 (identity ▸ hi.1)).elim
  have inj : Set.InjOn line (next.A.M \ first.A.M) := by
    intro i hi j hj eq
    exact same_support_rod next.A.plan.diagram (next.A.plan.spines.sub hi.1)
      (next.A.plan.spines.sub hj.1) ⟨(congrArg Prod.fst eq).symm, (congrArg Prod.snd eq).symm⟩
  have card : (next.A.M \ first.A.M).ncard ≤ axes.card := by
    calc
      _ ≤ (code '' (axes : Set Segment)).ncard :=
        Set.ncard_le_ncard_of_injOn line charge inj (axes.finite_toSet.image code)
      _ ≤ (axes : Set Segment).ncard := Set.ncard_image_le axes.finite_toSet
      _ = axes.card := Set.ncard_coe_finset _
  have split := Set.ncard_sdiff_add_ncard_of_subset advance.marks
    (next.A.plan.diagram.finite.subset next.A.plan.spines.sub)
  have increment : next.A.M.ncard - first.A.M.ncard ≤ axes.card := by omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ increment) _).trans budget
end MISR.Integration.Global
