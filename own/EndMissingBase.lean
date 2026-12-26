module
public import EndFiber
public import EndOrigin

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndMissing
open EndFiber
variable {P X : Type} [LE X] {T : Transfer P X} {S : Strip X P X} {V : X → Prop}
    {next : Copy P X → Option (Copy P X)} {p : Bool}

/-- Same geometric and link data as for a pair of tips, without
requiring either tip to survive. One missing end suffices for Broken. -/
structure Data (T : Transfer P X) (S : Strip X P X) (V : X → Prop)
    (next : Copy P X → Option (Copy P X)) where
  convex : ConvexI V
  inside : ∀ x, V x → S.dom x
  status : ∀ x y, V x → V y → rowStatus T.send S x = rowStatus T.send S y
  geometry : ∀ r i, i ≤ S.d →
    (∀ x, V x → (T.send (S.orientedEntry r x i)).isSome = true) →
    Nonempty (PortChart T V (fun x => S.orientedEntry r x i))
  links : ∀ e f, InRow S V e → Sent T.send e f →
    next f.1 = some f.2 ∧ next f.2 = some f.1

def Absent (T : Transfer P X) (S : Strip X P X) (V : X → Prop) (r : Bool) :=
  ∀ x, V x → T.send (S.tip r x) = none

def Present (T : Transfer P X) (S : Strip X P X) (V : X → Prop) (r : Bool) :=
  ∀ x, V x → (T.send (S.tip r x)).isSome = true

theorem broken (h : Absent T S V p) : Broken T.send S V := by
  intro x hx _
  refine ⟨S.lastRow p,S.last_le p,?_⟩
  rintro ⟨w,a,b⟩
  have miss := h x hx
  cases p
  · exact (nomatch (miss.symm.trans a))
  · exact (nomatch (miss.symm.trans b))

theorem no_return [LT X] {N m i : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {D : Book m i (G.rows s)}
    {R : ReturnMap X} {r : Bool} (graph : D.Graph R r)
    (h : Absent T (G.rows s) V p) (f : Edge P X) :
    ¬ T.image (fun e => D.turn e ∧ D.Arc V e) f := by
  rintro ⟨e,arc,a,b⟩
  obtain ⟨x,hx,rfl|rfl⟩ := (graph.arc_iff V e).mp arc
  · by_cases eq : p = r
    · subst p
      exact nomatch ((h _ hx.2.1).symm.trans a)
    have eq' : p = !r := by cases p <;> cases r <;> simp_all
    subst p
    exact nomatch ((h _ hx.2.2).symm.trans b)
  · by_cases eq : p = r
    · subst p
      exact nomatch ((h _ hx.2.1).symm.trans b)
    have eq' : p = !r := by cases p <;> cases r <;> simp_all
    subst p
    exact nomatch ((h _ hx.2.2).symm.trans a)

namespace Data
variable (D : Data T S V next)

include D in
theorem constant {x y : X} (hx : V x) (hy : V y) (r : Bool)
    {i : Nat} (hi : i ≤ S.d) :
    (T.send (S.orientedEntry r x i)).isSome = (T.send (S.orientedEntry r y i)).isSome ∧
    (Joined T.send (S.orientedEntry r x i) ↔ Joined T.send (S.orientedEntry r y i)) := by
  have st := D.status x y hx hy
  cases r with
  | false =>
    have eq := congrFun st ⟨i,by omega⟩
    exact ⟨congrArg Prod.fst eq,Iff.of_eq (congrArg (fun o => o.2.2) eq)⟩
  | true =>
    have eq := congrFun st ⟨S.d-i,by omega⟩
    exact ⟨congrArg (fun o => o.2.1) eq,by
      simp only [Strip.orientedEntry,ite_true,joined_flip]
      exact Iff.of_eq (congrArg (fun o => o.2.2) eq)⟩

include D in
theorem tips (r : Bool) : Present T S V r ∨ Absent T S V r := by
  by_cases h : Present T S V r
  · exact .inl h
  right
  intro x hx
  cases e : T.send (S.tip r x) with
  | none => rfl
  | some w =>
    apply False.elim
    apply h
    intro y hy
    have a := (D.constant hy hx r (Nat.zero_le _)).1
    rw [S.orientedEntry_start,S.orientedEntry_start,e] at a
    exact a

variable (alive : Present T S V p)
include alive in
theorem maximum : ∃ n, n ≤ S.d ∧ (∀ x, V x → reaches T S p x n) ∧
    ∀ i, i ≤ S.d → (∀ x, V x → reaches T S p x i) → i ≤ n := by
  apply last_index
  intro x hx
  refine ⟨?_,fun j lt => False.elim (Nat.not_lt_zero _ lt)⟩
  rw [S.orientedEntry_start]
  exact alive x hx

noncomputable def depth (alive : Present T S V p) := (maximum alive).choose

theorem depth_le (alive : Present T S V p) : depth alive ≤ S.d :=
  (maximum alive).choose_spec.1

include D in
theorem reach (alive : Present T S V p) {x : X} (hx : V x) {i : Nat} (hi : i ≤ S.d) :
    reaches T S p x i ↔ i ≤ depth alive := by
  constructor
  · intro a
    apply (maximum alive).choose_spec.2.2 i hi
    intro y hy
    refine ⟨(D.constant hy hx p hi).1.trans a.1,?_⟩
    intro j hj
    exact (D.constant hx hy p (i:=j) (by omega)).2.mp (a.2 j hj)
  · intro bound
    have top : reaches T S p x (depth alive) := (maximum alive).choose_spec.2.1 x hx
    refine ⟨?_,fun j hj => top.2 j (by omega)⟩
    rcases Nat.eq_or_lt_of_le bound with e|lt
    · rw [e]; exact top.1
    obtain ⟨_,h,_⟩ := top.2 i lt
    rw [h]; rfl

end Data

end MISR.Walk.Overlay.Cyclic.EndMissing

