module
public import FringeTests
public import SharpPriority
public import BatchTests
public import GeometricRound
public import Physical

/-! # Noninterference, pointwise selection and its probability

Main theorem with elementary physical graph connectivity. The input
has old layers, pending maps with the matching property, and one
treatment for each original signature. The competitors quantify over
all parameters of every surviving piece, including auxiliary pairs.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
open Priority
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}


theorem rival_invariant (W V : Policy J X m N) (p : B.Point) :
    Rival W p = Rival V p := by
  funext a
  unfold Rival Faces
  simp only [opposite_iff]

theorem physical_probability (W : Policy J X m N) (C : Loops P X m)
    (l : List B.Atom) (nd : l.Nodup) (all : ∀ a, a ∈ l) (p : B.Point) :
    let R := PhysicalRival W C p
    let d := (rivals l R).length
    let prob := (winsCount l p.atom R : Rat) / (orders l).length
    ¬ R p.atom ∧ d ≤ 2 ∧ prob = 1 / ((d + 1 : Nat) : Rat) ∧ (1 : Rat)/3 ≤ prob := by
  rw [physical_rival]
  exact ⟨no_self W p,(probability W l nd all p).1,chance_eq W l nd all p,one_third W l nd all p⟩

end MISR.Walk.Overlay.Plan

namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Priority Lean.Grind
variable {X J P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}

/-- Simultaneous theorem using the physical incidence graph throughout. -/
theorem simultaneous (F : Family J X m L) (c : Complete X) (res : Fin m) :
    let B := F.plan c res
    ∃ l : List B.Atom, l.Nodup ∧ (∀ a, a ∈ l) ∧ 0 < (orders l).length ∧
      ∀ (W : Policy J X m N) (C : Loops P X m),
        (∀ k a b x y, B.Support k a x → B.Support k b y → B.Physical W C k x y → a = b) ∧
        (∀ k a x y, B.Support k a x →
          (B.Physical W C k x y ↔ B.Physical (Only W a) C k x y)) ∧
        (∀ (p : B.Point) r k y,
          B.Physical W C k (p.tip r) y ↔ (L k.val).Together (p.tip r) y) ∧
        (∀ π ∈ orders l, ∀ p d : B.Point,
          Wins π p.atom (PhysicalRival W C p) → Wins π d.atom (PhysicalRival W C d) →
          ∀ k r s, B.Physical W C k (p.tip r) (d.tip s) → p = d ∧ r = s) ∧
        ∀ p : B.Point,
          let R := PhysicalRival W C p
          let d := (rivals l R).length
          let prob := (winsCount l p.atom R : Rat) / (orders l).length
          ¬ R p.atom ∧ d ≤ 2 ∧ prob = 1 / ((d + 1 : Nat) : Rat) ∧ (1 : Rat)/3 ≤ prob := by
  intro B
  obtain ⟨l,nd,full,pos,h⟩ := F.round_result c res
  refine ⟨l,nd,full,pos,fun W C => ⟨?_,?_,?_,?_,physical_probability W C l nd full⟩⟩
  · exact fun _ _ _ _ _ f g e => f.noninterference g e.reach
  · exact fun _ _ _ _ f => f.alone
  · exact fun p r _ _ => p.physical r
  · intro π hp p d
    rw [physical_rival,physical_rival]
    exact fun f g k r s e => (h W).2.2.2.1 π hp p d f g k r s e.reach

end MISR.Walk.Marked.Family
