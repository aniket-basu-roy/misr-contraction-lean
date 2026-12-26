module
public import StaggerWitness

/-! # Iteration and the original geometric family -/
@[expose] public section
namespace MISR.Walk.Overlay
open Plan Lean.Grind

/-- History on a common physical alphabet. Transfers can discard offers.
The step at a rebuild uses the actual packed output in every version. -/
inductive Staggered (P X : Type) [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] (m : Nat) : Offers (Copy P X) → Prop where
  | initial {A : Offers (Copy P X)} (empty : ∀ j, j < m → ∀ w, A j w → w = []) :
      Staggered P X m A
  | transfer {A D : Offers (Copy P X)} {T : Copy P X → Option (Copy P X)}
      (prev : Staggered P X m A) (inj : PartialInjection T) (lift : LocalLift m T A D) :
      Staggered P X m D
  | rebuild {J : Type} {N M : Nat} {mate : Copy P X → Option (Copy P X)}
      {L : Nat → Layer X P X N mate} {B : Plan J X m L} (R : Plan.Round B)
      (U : Plan.Round.Displays B) {out : Nat → Layer X P X M R.next}
      (prev : Staggered P X m (oldOffers L)) (h : R.Packed (R.table U) out) :
      Staggered P X m (oldOffers out)

variable {P X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m : Nat} {A : Offers (Copy P X)}

theorem Staggered.invariant (built : Staggered P X m A) : Invariant m A := by
  induction built with
  | initial empty =>
    intro V w pos shared
    have nil := empty _ (V.valid 0 pos) w (shared 0 pos)
    rw [nil,List.length_nil]
    exact Nat.pow_pos (by decide)
  | transfer _ inj lift ih => exact transfer_invariant ih inj lift
  | rebuild R U _ h ih => exact R.simultaneous U _ h ih

theorem Staggered.bound (built : Staggered P X m A) (V : Versions m)
    (w : Word (Copy P X)) (pos : 0 < V.size) (off : Shared A V w) :
    w.length + 1 ≤ 2 ^ (m - V.size) := built.invariant V w pos off

end MISR.Walk.Overlay

namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind
variable {X J P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    (F : Family J X m L) (c : Complete X) (res : Fin m)

/-- There is no independent choice of grids, marks or residue orders
between different versions of a rebuilt list. -/
noncomputable def displays : Plan.Round.Displays (F.plan c res) := by
  intro a
  exact match h : F.treatment a with
  | .plain g => .plain g
  | .returning j A ts => .moving A c ts res (by
    change (F.treatment a).localBatch c res = _
    rw [h]; rfl)

/-- Exact access to the display of any returning family member. -/
theorem displays_at (a : Label J m N) {j : Fin m} (A : Charts (F.pending a.1) a.2 j)
    (ts : List {t // (F.pending a.1).cell a.2 t})
    (h : F.treatment a = .returning j A ts) :
    ∃ eq : (F.plan c res).batch a = A.batch c ts res,
      F.displays c res a = .moving A c ts res eq := by
  have eq : (F.plan c res).batch a = A.batch c ts res := by
    change (F.treatment a).localBatch c res = _
    rw [h]; rfl
  refine ⟨eq,?_⟩
  unfold displays
  split
  · rename_i g e
    rw [h] at e
    contradiction
  · rename_i l C ys e
    rw [h] at e
    cases e
    rfl

/-- One decision partition suffices for every order. This produces
actual rebuilt layers satisfying the old counting bounds, the new
simultaneous invariant, and the multi-return witness certificates. -/
theorem staggered_installation (full : ∀ i, (F.pending i).FullLegs)
    (hi : Invariant m (oldOffers L)) :
    ∃ D : DecisionData (F.plan c res), D.Valid ∧ D.keys.length ≤ 9*D.atoms.length ∧
    ∀ π : List (F.plan c res).Atom,
      let R := F.round c res full D π
      let U := F.displays c res
      ∃ M, ∃ out : Nat → Layer X P X M R.next,
        R.Installed (R.table U) out ∧
        Plan.Round.total m out ≤ Plan.Round.total m L +
          3*m*(F.initial.length + D.keys.length) ∧
        R.losses.length ≤ D.keys.length ∧
        Invariant m (oldOffers out) ∧
        (PrefixClosed m (oldOffers L) → PrefixClosed m (oldOffers out)) ∧
        (∀ k : Fin m, ∀ w, oldOffers out k.val w → 2 ≤ hits R.flag w →
          BlockData m (oldOffers L) (oldOffers out) R.flag w) := by
  obtain ⟨D,ok,lim⟩ := F.from_full_links c res full
  refine ⟨D,ok,lim,?_⟩
  intro π R U
  obtain ⟨M,out,h⟩ := R.install (R.table U)
  exact ⟨M,out,h,h.2.2.1,h.2.2.2.1,R.simultaneous U out h.1 hi,
    R.post_prefix U out h.1,fun k => R.all_witnesses U out h.1 k.val k.isLt⟩

end MISR.Walk.Marked.Family
