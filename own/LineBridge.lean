module
public import PLChart
public import Extension

/-! # The increasing piecewise-linear extension of the actual local return -/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind

variable {X : Type} [LT X]

/-- Exact preimage of every basic open interval, in both directions. -/
theorem Auto.open_preimage (T : Auto X) (r : Bool) (a b x : X) :
    (a < T.map r x ∧ T.map r x < b) ↔ (T.map (!r) a < x ∧ x < T.map (!r) b) := by
  have l := T.mono (!r) a (T.map r x)
  have h := T.mono (!r) (T.map r x) b
  rw [T.inv] at l h
  exact and_congr l.symm h.symm

variable [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

namespace Window
variable (W : Window X)

omit [OrderedRing X] in
theorem global_pl (r : Bool) (h : PLOn (W.dom r) (W.f r)) :
    PLOn (fun _ => True) (W.extend r) := by
  have left : ConvexI (fun x => x ≤ W.low r) := by
    intro _ _ _ _ z _ yz
    exact Std.le_trans yz z
  have right : ConvexI (fun x => W.high r ≤ x) := by
    intro _ _ _ x _ xy _
    exact Std.le_trans x xy
  have middle : ConvexI (fun x => W.low r < x ∧ x < W.high r) := by
    intro _ _ _ x z xy yz
    exact ⟨Std.lt_of_lt_of_le x.1 xy,Std.lt_of_le_of_lt yz z.2⟩
  have a : PLOn (fun x => x ≤ W.low r) (W.extend r) :=
    (PLOn.translate left (W.low (!r) - W.low r)).congr (fun _ e => (W.left r e).symm)
  have b : PLOn (fun x => W.high r ≤ x) (W.extend r) :=
    (PLOn.translate right (W.high (!r) - W.high r)).congr (fun _ e => (W.right r e).symm)
  have mid : PLOn (fun x => W.low r < x ∧ x < W.high r) (W.extend r) :=
    (h.restrict middle (fun _ e => (W.side r).inner e.1 e.2)).congr
      (fun _ e => (W.center r e.1 e.2).symm)
  apply ((a.union b).union mid).restrict (by intro _ _ _ _ _ _ _; trivial)
  intro x _
  by_cases l : x ≤ W.low r
  · exact Or.inl (Or.inl l)
  by_cases g : W.high r ≤ x
  · exact Or.inl (Or.inr g)
  exact Or.inr ⟨Std.not_le.mp l,Std.not_le.mp g⟩

theorem low_fixed_iff : W.auto.Fixed (W.low false) ↔ W.low true = W.low false := by
  change W.extend false _ = _ ↔ _
  simp only [W.low_eq, Bool.not_false]

theorem high_fixed_iff : W.auto.Fixed (W.high false) ↔ W.high true = W.high false := by
  change W.extend false _ = _ ↔ _
  simp only [W.high_eq, Bool.not_false]

end Window

variable {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m}

/-- Local hypotheses on a single atom. The bounding interval can enclose
both images strictly. No endpoint ownership or extension is given. -/
structure Charts (H : Pending X m L) (s : Signature m N) (j : Fin m) where
  conflict : H.InternalAt s j
  full : H.FullLegs
  bounded : Bounded (((L j.val).rows (s j false).1).dom)
  signs : PortSigns P
  path : ((L j.val).rows (s j false).1).SignedBy signs
  pending : H.pair.SignedBy signs
  legs : ∀ r, PLOn H.pair.dom (H.pair.level r)
  rows : ∀ r, let S := (L j.val).rows (s j r).1
              PLOn S.dom (S.level (S.lastRow (s j r).2))

namespace Charts
variable (A : Charts H s j)

include A in
omit [LT X] [Std.LawfulOrderLT X] [Std.IsLinearOrder X] [OrderedRing X] in
theorem range_bound (r : Bool) : Bounded (H.imageAt s j r) := by
  obtain ⟨u,v,h⟩ := A.bounded
  refine ⟨u,v,fun x hx => h x ?_⟩
  have m := ((H.imageAt_iff s j r x).mp hx).1
  rw [A.conflict.slot r] at m
  exact m

noncomputable def window (c : Complete X) : Window X where
  dom := H.imageAt s j
  side r := Classical.choice (Ends.existence c (A.range_bound r)
    (by obtain ⟨_,_,x,hx⟩ := (H.conflict_iff s j).mp A.conflict
        exact ⟨x,Pending.at_leg hx r⟩) (H.imageAt_convex A.full s j r))
  f := A.conflict.rho
  into r _ h := A.conflict.rho_image r h
  order r _ _ h k := A.conflict.rho_order A.signs A.path A.pending r h k
  back r _ h := A.conflict.rho_reverse r h

noncomputable def line (c : Complete X) := (A.window c).auto

theorem extends_on (c : Complete X) (r : Bool) {x : X} (h : H.imageAt s j r x) :
    (A.line c).map r x = A.conflict.rho r x := (A.window c).agree r h

theorem piecewise (c : Complete X) (r : Bool) : PLOn (fun _ => True) ((A.line c).map r) :=
  (A.window c).global_pl r (rho_pl A.conflict A.full A.legs A.rows r)

end Charts
end MISR.Walk.Marked
