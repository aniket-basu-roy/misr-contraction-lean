module
public import CyclicTests

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndFiber
variable {P X : Type} [LE X]

/-- Index the two lists by their original end. Each is read inward
from the surviving tip, so the splice slot is false on both. -/
def slot (r : Bool) : Fin 2 := if r then 1 else 0

def side (i : Fin 2) := decide (i.val = 1)

theorem side_slot (r : Bool) : side (slot r) = r := by cases r <;> rfl
theorem slot_side (i : Fin 2) : slot (side i) = i := by
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl <;> rfl

/-- A row-level interval bijection to its image, as supplied by the
panel transfer on an interval with no changes of chart. -/
structure PortChart (T : Transfer P X) (V : X → Prop) (c : X → Copy P X) where
  panel : P
  port : Bool
  level : X → X
  sent : ∀ x, V x → T.send (c x) = some ((panel,level x),port)
  orient : Oriented V level
  image : ConvexI (fun y => ∃ x, V x ∧ level x = y)

/-- Chart data are needed only at present ports. No surviving row
list, maximal-length assertion, or assumption on disjointness of the
two ends is included. -/
structure Data (T : Transfer P X) (S : Strip X P X) (V : X → Prop)
    (next : Copy P X → Option (Copy P X)) where
  convex : ConvexI V
  inside : ∀ x, V x → S.dom x
  status : ∀ x y, V x → V y → rowStatus T.send S x = rowStatus T.send S y
  broken : Broken T.send S V
  tips : ∀ r x, V x → (T.send (S.tip r x)).isSome = true
  geometry : ∀ r i, i ≤ S.d →
    (∀ x, V x → (T.send (S.orientedEntry r x i)).isSome = true) →
    Nonempty (PortChart T V (fun x => S.orientedEntry r x i))
  links : ∀ e f, InRow S V e → Sent T.send e f →
    next f.1 = some f.2 ∧ next f.2 = some f.1

/-- Inward traversal can reach row i provided the entrance there
arrives and all previous switches are joined. -/
def reaches (T : Transfer P X) (S : Strip X P X) (r : Bool) (x : X) (i : Nat) :=
  (T.send (S.orientedEntry r x i)).isSome = true ∧
    ∀ j, j < i → Joined T.send (S.orientedEntry r x j)

theorem last_index (A : Nat → Prop) (zero : A 0) (n : Nat) :
    ∃ i, i ≤ n ∧ A i ∧ ∀ j, j ≤ n → A j → j ≤ i := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,zero,fun _ h _ => h⟩
  | succ n ih =>
    by_cases h : A (n+1)
    · exact ⟨n+1,Nat.le_refl _,h,fun _ l _ => l⟩
    obtain ⟨i,l,act,mx⟩ := ih
    refine ⟨i,by omega,act,?_⟩
    intro j le a
    have : j ≠ n+1 := fun eq => h (eq ▸ a)
    exact mx _ (by omega) a

namespace Data
variable {T : Transfer P X} {S : Strip X P X} {V : X → Prop}
    {next : Copy P X → Option (Copy P X)} (D : Data T S V next)

include D

theorem constant (r : Bool) {x y : X} (hx : V x) (hy : V y) {i : Nat} (hi : i ≤ S.d) :
    (T.send (S.orientedEntry r x i)).isSome = (T.send (S.orientedEntry r y i)).isSome ∧
    (Joined T.send (S.orientedEntry r x i) ↔ Joined T.send (S.orientedEntry r y i)) := by
  have st := D.status x y hx hy
  cases r with
  | false =>
    have p := congrFun st ⟨i,by omega⟩
    exact ⟨congrArg Prod.fst p, Iff.of_eq (congrArg (fun q => q.2.2) p)⟩
  | true =>
    have p := congrFun st ⟨S.d-i,by omega⟩
    exact ⟨congrArg (fun q => q.2.1) p,by
      simp only [Strip.orientedEntry,ite_true,joined_flip]
      exact Iff.of_eq (congrArg (fun q => q.2.2) p)⟩

theorem reach_all (r : Bool) {x : X} (hx : V x) {i : Nat} (hi : i ≤ S.d)
    (h : reaches T S r x i) : ∀ y, V y → reaches T S r y i := by
  intro y hy
  refine ⟨(D.constant r hx hy hi).1.symm.trans h.1,?_⟩
  intro j hj
  exact (D.constant r hx hy (i:=j) (by omega)).2.mp (h.2 j hj)

theorem maximum (r : Bool) :
    ∃ i, i ≤ S.d ∧ (∀ x, V x → reaches T S r x i) ∧
      ∀ j, j ≤ S.d → (∀ x, V x → reaches T S r x j) → j ≤ i := by
  apply last_index
  intro x hx
  refine ⟨?_,by intro j l; omega⟩
  rw [S.orientedEntry_start]
  exact D.tips r x hx

noncomputable def depth (r : Bool) := (D.maximum r).choose

theorem depth_le (r : Bool) : D.depth r ≤ S.d := (D.maximum r).choose_spec.1

theorem reaches_iff (r : Bool) {x : X} (hx : V x) {i : Nat} (hi : i ≤ S.d) :
    reaches T S r x i ↔ i ≤ D.depth r := by
  constructor
  · intro reach
    exact (D.maximum r).choose_spec.2.2 i hi (D.reach_all r hx hi reach)
  intro bound
  have top : reaches T S r x (D.depth r) := (D.maximum r).choose_spec.2.1 x hx
  refine ⟨?_,fun j hj => top.2 j (by omega)⟩
  rcases Nat.eq_or_lt_of_le bound with h|h
  · rw [h]
    exact top.1
  obtain ⟨u,p,_⟩ := top.2 i h
  rw [p]
  rfl

theorem first_failure (r : Bool) {x : X} (hx : V x) (more : D.depth r < S.d) :
    ¬ Joined T.send (S.orientedEntry r x (D.depth r)) ∨
      T.send (S.orientedEntry r x (D.depth r + 1)) = none := by
  by_cases join : Joined T.send (S.orientedEntry r x (D.depth r))
  · right
    cases eq : T.send (S.orientedEntry r x (D.depth r + 1)) with
    | none => rfl
    | some p =>
      have m := (D.reaches_iff r hx (i:=D.depth r + 1) more).mp
      apply False.elim
      apply Nat.not_succ_le_self (D.depth r)
      apply m
      refine ⟨by rw [eq]; rfl,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|h
      · rwa [h]
      exact ((D.reaches_iff r hx (D.depth_le r)).mpr (Nat.le_refl _)).2 j h
  · exact .inl join

end Data

end MISR.Walk.Overlay.Cyclic.EndFiber

