module
public import InstallExact

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

variable [Std.IsLinearOrder X] (W : Permissions J X P m N)
    {M : Nat} (out : Nat → Layer X P X M R.next)

/-- The output is the actual simultaneous assembly up to empty padding.
Each old vertex is still owned exactly once. Each old cyclic list survives
intact. All surviving pending intervals use the unchanged physical pair
maps, regardless of which new list owns a point. -/
def Installed : Prop :=
  R.Packed W out ∧
  (∀ k : Fin m, size (out k.val) ≤ size (L k.val) + 3*(R.active.length + R.D.keys.length)) ∧
  total m out ≤ total m L + 3*m*(R.active.length + R.D.keys.length) ∧
  R.losses.length ≤ R.D.keys.length ∧
  (∀ (k : Fin m) (v : P × X),
    ((L k.val).covered v ↔ ∃ i d t, (out k.val).rowAt i d t v ∧
      ∀ j e u, (out k.val).rowAt j e u v → i = j ∧ d = e ∧ t = u) ∧
    ((out k.val).covered v ↔ ∃ i d t, (L k.val).rowAt i d t v ∧
      ∀ j e u, (L k.val).rowAt j e u v → i = j ∧ d = e ∧ t = u)) ∧
  (∀ (k : Fin m) (a : Fin N),
    ((L k.val).rows a).cyclic = true → (∃ t, ((L k.val).rows a).dom t) →
    ∃ i, (out k.val).rows i = (L k.val).rows a ∧
      (out k.val).cyclicWords i = (L k.val).cyclicWords a) ∧
  (∀ (k : Fin m) (a : Label J m N),
    (B.pending a.1).InternalAt a.2 k → (∃ x, (B.batch a).reserve false x) →
    ∃ i, (out k.val).rows i = R.primitive k a ∧ (out k.val).cyclicWords i = W k a) ∧
  (∀ k : Fin m, size (out k.val) = (R.addresses k).length) ∧
  (∀ (k : Fin m) z w, (out k.val).Primitive z w ↔
    (L k.val).Primitive z w ∨ R.BridgeEdge k z w) ∧
  (∀ (k : Fin m) (q : B.Key) t, R.D.cell q t →
    ((out k.val).Primitive (q.1.piece.pair.tip false t) (q.1.piece.pair.tip true t) ↔
      R.D.Accept R.π q ∧ ∀ r, R.D.omitAt q r ≠ k)) ∧
  (∀ (k : Fin m) (a : Label J m N) t, Both (B:=B) a t →
    ((out k.val).Primitive ((B.pending a.1).pair.tip false t)
      ((B.pending a.1).pair.tip true t) ↔ ¬ (B.pending a.1).InternalAt a.2 k)) ∧
  ∃ (cov : ∀ k : Fin m, ∀ v, (out k.val).covered v ↔ (L k.val).covered v)
    (safe : ∀ (p : B.Point) r (k : Fin m), (out k.val).pathOnly (p.tip r).1),
       R.CarryValid out cov safe

theorem installed (h : R.Packed W out) : R.Installed W out :=
  ⟨h,R.by_version W out h,R.count W out h,R.losses_bound,R.ownership W out h,
    R.cycle_unchanged W out h,R.primitive_kept W out h,
    R.exact_size W out h,fun k z w =>
      (R.packed_edges W out h k z w).trans (R.primitive_edges k W z w),
    fun k _ _ => R.after_decision W out h k,fun k _ _ => R.after_interior W out h k,
    R.cover W out h,R.final_safe W out h,R.carry_valid out _ _⟩

theorem install : ∃ M, ∃ out : Nat → Layer X P X M R.next, R.Installed W out := by
  obtain ⟨M,out,h⟩ := R.pack W
  exact ⟨M,out,R.installed W out h⟩

end MISR.Walk.Overlay.Plan.Round

namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind
variable {X J P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    (F : Family J X m L) (c : Complete X) (res : Fin m)

/-- One decision partition works for every priority order and cyclic
permission table. S counts live lists over versions. P counts whole
pending restrictions only once. -/
theorem installation (full : ∀ i, (F.pending i).FullLegs) :
    ∃ D : DecisionData (F.plan c res), D.Valid ∧ D.keys.length ≤ 9*D.atoms.length ∧
    ∀ (π : List (F.plan c res).Atom) (W : Plan.Round.Permissions J X P m N),
      let R := F.round c res full D π
      ∃ M, ∃ out : Nat → Layer X P X M R.next,
        R.Installed W out ∧
        Plan.Round.total m out ≤ Plan.Round.total m L +
          3*m*(F.initial.length + D.keys.length) ∧
        R.losses.length ≤ D.keys.length := by
  obtain ⟨D,ok,lim⟩ := F.from_full_links c res full
  refine ⟨D,ok,lim,?_⟩
  intro π W R
  obtain ⟨M,out,h⟩ := R.install W
  exact ⟨M,out,h,h.2.2.1,h.2.2.2.1⟩

end MISR.Walk.Marked.Family

