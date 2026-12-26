module
public import ResidualFull

/-! # At most nine decision intervals per residual atom on average -/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
open Priority
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

variable [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

namespace DecisionData
variable (D : DecisionData B)

/-- K is the size of a duplicate-free list of all residual labels. -/
def Valid : Prop :=
  D.atoms.Nodup ∧ (∀ a, a ∈ D.atoms) ∧
  (legs D.atoms).length = 2*D.atoms.length ∧
  ((legs D.atoms).map fun e => (Leg.hits D.pos D.atoms e).length).sum ≤ 4*D.atoms.length ∧
  D.keys.Nodup ∧ D.keys.length ≤ 9*D.atoms.length ∧
  (∀ k ∈ D.keys,
    (∃ x, D.cell k x) ∧ ConvexI (D.cell k) ∧ (D.piece k).FullLegs ∧
    (∀ t, (D.piece k).pair.dom t ↔ D.cell k t) ∧
    (∀ r t, (D.piece k).pair.tip r t = k.1.piece.pair.tip r t) ∧
    (∀ t, D.cell k t → ∀ r, k.1.piece.best t r (D.omitAt k r) ∧
      ∀ j, k.1.piece.best t r j → D.omitAt k r ≤ j)) ∧
  (∀ p : B.Point, D.key p ∈ D.keys ∧ D.cell (D.key p) p.t ∧
    ∀ k : B.Key, p.atom = k.1 → D.cell k p.t → D.key p = k) ∧
  ∀ (W : Policy J X m N) (C : Loops P X m) (π : List B.Atom) (p : B.Point),
    (∀ r a, Faces W p r a ↔ ∃ s, D.label (D.key p) r = some (a,s)) ∧
    (∀ r, D.label (D.key p) r = none ↔ ∀ a, ¬ Faces W p r a) ∧
    (PhysicalRival W C p = D.competitors (D.key p)) ∧
    (Wins π p.atom (PhysicalRival W C p) ↔ D.Accept π (D.key p)) ∧
    (Selected W π p ↔ D.Accept π (D.key p))

/-- All decisions are constant on the listed cells, for every priority
permutation and every interior installation. No second overlay is needed. -/
theorem nine : D.Valid := by
  refine ⟨D.nd,D.all,legs_length _,Leg.sum_hits D.pos D.atoms D.full D.nd,
    D.nodup,D.count,?_,?_,?_⟩
  · exact fun k h => ⟨(D.mem_keys k).mp h,D.convex k,D.piece_full k,
      D.piece_dom k,D.piece_tip k,fun _ g => D.omission g⟩
  · exact fun p => ⟨D.listed p,D.owns p,fun _ eq h => D.unique p eq h⟩
  · exact fun W C π p => ⟨D.facing W p,D.absent W p,D.physical_eq W C p,
      D.physical W C π p,D.selected W π p⟩

theorem empty (h : D.atoms.length = 0) : D.keys = [] := by
  apply List.length_eq_zero_iff.mp
  have eq := D.count
  omega

/-- Changing the enumeration cannot change K. -/
theorem count_any (l : List B.Atom) (nd : l.Nodup) (all : ∀ a, a ∈ l) :
    D.keys.length ≤ 9*l.length := by
  have eq : D.atoms.Perm l := (List.perm_ext_iff_of_nodup D.nd nd).mpr
    (fun a => iff_of_true (D.all a) (all a))
  rw [← eq.length_eq]
  exact D.count

end DecisionData
end MISR.Walk.Overlay.Plan

namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind
variable {X P J : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    (F : Family J X m L) (c : Complete X) (res : Fin m)

/-- The local full-image condition is needed on active plain cells only.
Returning cells supply full images through their Charts data. -/
theorem decision_intervals (h : F.PlainFull) :
    ∃ D : DecisionData (F.plan c res),
      (∀ a : (F.plan c res).Atom, ∃ t, a.dom t) ∧
      D.Valid ∧ D.keys.length ≤ 9*D.atoms.length := by
  obtain ⟨D⟩ := F.decision_data c res h
  exact ⟨D,fun a => (F.residual_regular c res h a).2,D.nine,D.count⟩

theorem from_full_links (full : ∀ i, (F.pending i).FullLegs) :
    ∃ D : DecisionData (F.plan c res), D.Valid ∧ D.keys.length ≤ 9*D.atoms.length := by
  obtain ⟨D,_,ok,lim⟩ := F.decision_intervals c res (F.plain_of_full full)
  exact ⟨D,ok,lim⟩

end MISR.Walk.Marked.Family
