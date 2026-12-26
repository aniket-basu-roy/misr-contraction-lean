module
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

/-! Independent specification using the region and corner conventions of
Kisfaludi-Bak's Lax610153. No project imports or proof hypotheses. -/
namespace MISR.Statement

abbrev Point := ℝ × ℝ
abbrev Region := Set Point
abbrev Frame := Point × Point

def proper (A : Frame) : Prop := A.1.1 < A.2.1 ∧ A.1.2 < A.2.2
def box (A : Frame) : Region := Set.Icc A.1.1 A.2.1 ×ˢ Set.Icc A.1.2 A.2.2
def inside (A : Frame) : Region := Set.Ioo A.1.1 A.2.1 ×ˢ Set.Ioo A.1.2 A.2.2
def regular (P : Region) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Frame), (∀ i, proper (A i)) ∧ P = ⋃ i, box (A i)

def offset (p t : ℝ) (positive : Bool) : ℝ := if positive then p + t else p - t

def quadrant (P : Region) (p : Point) (right up : Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
    (offset p.1 x right, offset p.2 y up) ∈ P

/-- The extra Boolean distinguishes the two incidences of a point contact. -/
def corners (P : Region) : Set (Point × Bool) :=
  {z | let q := quadrant P z.1
       let a := q true true ↔ q false false
       let b := q false true ↔ q true false
       (z.2 = false ∧ ¬ (a ↔ b)) ∨ (a ∧ b ∧ ¬ (q true true ↔ q false true))}

noncomputable def sides (P : Region) : ℕ := (corners P).ncard

inductive Tree (W : ℕ) : Region → Set Region → Prop
  | leaf (P : Region) (reg : regular P) (budget : sides P ≤ W) : Tree W P {P}
  | split (P : Region) (children : Finset Region) (V : Region → Set Region)
      (reg : regular P) (ne : children.Nonempty)
      (cover : (⋃ Q ∈ children, Q) = P)
      (apart : (children : Set Region).PairwiseDisjoint interior)
      (budget : sides P + (∑ Q ∈ children, sides Q) ≤ W)
      (below : ∀ Q ∈ children, Tree W Q (V Q)) :
      Tree W P (⋃ Q ∈ children, V Q)

structure Segment where
  vertical : Bool
  lo : ℝ
  hi : ℝ
  level : ℝ
  length_pos : lo < hi
def trace (a b c : ℝ) : Region := Set.Icc a b ×ˢ {c}

def points (s : Segment) : Region :=
  if s.vertical then {s.level} ×ˢ Set.Icc s.lo s.hi else trace s.lo s.hi s.level

def Input {ι : Type} (S : ι → Segment) (V : Finset ι) (A : Frame) : Prop :=
  (∀ i ∈ V, points (S i) ⊆ inside A) ∧
  (V : Set ι).PairwiseDisjoint (fun i => points (S i)) ∧
  (V : Set ι).Pairwise (fun i j => ¬ ((S j).vertical = (S i).vertical ∧ (S j).level = (S i).level))

/-- The proposed improved segment-dissection theorem. -/
def Target : Prop :=
  ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ W : ℕ, W ≤ 2^(C * ⌈1 / ε⌉₊) ∧
      ∀ {ι : Type} (A : Frame), proper A → ∀ (S : ι → Segment) (V : Finset ι),
        Input S V A → ∃ T ⊆ V, (1 - ε) * (V.card : ℝ) ≤ (T.card : ℝ) ∧
          ∃ (U : Set Region) (leaf : ι → Region), Tree W (box A) U ∧
            Set.InjOn leaf (T : Set ι) ∧
            ∀ i ∈ T, leaf i ∈ U ∧ points (S i) ⊆ interior (leaf i)

end MISR.Statement
