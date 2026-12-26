module
public import CyclicBook

/-! # Uniformity on a parameter interval

The two transfer indicators and the survival of the switch are recorded
separately at each row. A cell is the maximal convex piece of one such
status, including all included endpoints and isolated singleton events.
No finiteness of the partition is needed for lifting.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] {T : Copy P X → Option (Copy P X)}
    {S : Strip X P X} {V : X → Prop}

def Intact (T : Copy P X → Option (Copy P X)) (S : Strip X P X) (V : X → Prop) :=
  ∀ t, V t → S.dom t → ∀ i, i ≤ S.d → Joined T (S.entry t i)

theorem Intact.at_row {z : Copy P X} (h : Intact T S V) (p : OnList S V z) : Joined T z := by
  obtain ⟨t,j,v,le,d,eq⟩ := p
  have a := h t v d j le
  by_cases same : (S.entry t j).2 = z.2
  · rw [← Prod.ext eq same]; exact a
  · have other : (!(S.entry t j).2) = z.2 := by
      cases e : (S.entry t j).2 <;> cases f : z.2 <;> simp_all
    rw [← show flip (S.entry t j) = z from Prod.ext eq other]
    exact a.flip_imp

/-- Uniformity of the surviving switches alone already suffices. -/
def Uniform (T : Copy P X → Option (Copy P X)) (S : Strip X P X) (V : X → Prop) :=
  ∀ t u, V t → S.dom t → V u → S.dom u → ∀ i, i ≤ S.d →
    (Joined T (S.entry t i) ↔ Joined T (S.entry u i))

theorem Uniform.dichotomy (h : Uniform T S V) : Intact T S V ∨ Broken T S V := by
  by_cases ok : Intact T S V
  · exact .inl ok
  right
  intro t v d
  apply Classical.byContradiction
  intro none
  apply ok
  intro u w c i le
  apply (h t u v d w c i le).mp
  exact Classical.byContradiction fun bad => none ⟨i,le,bad⟩

theorem uniform_point (T : Copy P X → Option (Copy P X)) (S : Strip X P X) (a : X) :
    Uniform T S (fun t => t = a) := by
  rintro t u rfl _ h _ i _
  rw [h]

theorem point_dichotomy (T : Copy P X → Option (Copy P X)) (S : Strip X P X) (a : X) :
    Intact T S (fun t => t = a) ∨ Broken T S (fun t => t = a) :=
  (uniform_point T S a).dichotomy

theorem Intact.exclusive (h : Intact T S V) {t : X} (v : V t) (d : S.dom t) :
    ¬ Broken T S V := by
  intro g
  obtain ⟨i,le,bad⟩ := g t v d
  exact bad (h t v d i le)

/-- The status remembers both copies separately, even at a broken switch. -/
def rowStatus (T : Copy P X → Option (Copy P X)) (S : Strip X P X)
    (t : X) (i : Fin (S.d+1)) : Bool × Bool × Prop :=
  let z := S.entry t i.val
  ((T z).isSome,(T (flip z)).isSome,Joined T z)

/-- A point belongs to the cell of a precisely when the entire interval
between them is live in V and carries the status at a. -/
def statusCell (T : Copy P X → Option (Copy P X)) (S : Strip X P X)
    (V : X → Prop) (a x : X) : Prop :=
  ∀ z, (a ≤ z ∧ z ≤ x) ∨ (x ≤ z ∧ z ≤ a) →
    V z ∧ S.dom z ∧ rowStatus T S z = rowStatus T S a

variable [Std.IsLinearOrder X] {a b x y : X}

theorem statusCell.point (h : statusCell T S V a x) :
    V x ∧ S.dom x ∧ rowStatus T S x = rowStatus T S a := by
  rcases (Std.le_total : a ≤ x ∨ x ≤ a) with l|l
  · exact h _ (.inl ⟨l,Std.le_refl _⟩)
  · exact h _ (.inr ⟨Std.le_refl _,l⟩)

theorem statusCell.self_iff : statusCell T S V x x ↔ V x ∧ S.dom x := by
  refine ⟨fun h => ⟨h.point.1,h.point.2.1⟩,?_⟩
  intro h z l
  have eq : x = z := l.elim (fun p => Std.le_antisymm p.1 p.2)
    (fun p => Std.le_antisymm p.1 p.2)
  subst z
  exact ⟨h.1,h.2,rfl⟩

theorem statusCell.symm (h : statusCell T S V a x) : statusCell T S V x a := by
  intro z l
  obtain ⟨v,d,s⟩ := h z l.symm
  exact ⟨v,d,s.trans h.point.2.2.symm⟩

theorem statusCell.trans (h : statusCell T S V a b) (g : statusCell T S V b x) :
    statusCell T S V a x := by
  have right (z : X) (k : (b ≤ z ∧ z ≤ x) ∨ (x ≤ z ∧ z ≤ b)) :
      V z ∧ S.dom z ∧ rowStatus T S z = rowStatus T S a := by
    obtain ⟨v,d,s⟩ := g z k
    exact ⟨v,d,s.trans h.point.2.2⟩
  intro z l
  rcases l with ⟨p,q⟩|⟨p,q⟩ <;> rcases (Std.le_total : z ≤ b ∨ b ≤ z) with u|u
  · exact h z (.inl ⟨p,u⟩)
  · exact right z (.inl ⟨u,q⟩)
  · exact right z (.inr ⟨p,u⟩)
  · exact h z (.inr ⟨u,q⟩)

theorem statusCell.convex (T : Copy P X → Option (Copy P X)) (S : Strip X P X)
    (V : X → Prop) (a : X) : ConvexI (statusCell T S V a) := by
  intro x y z l r xy yz t k
  rcases k with ⟨p,q⟩|⟨p,q⟩
  · exact r t (.inl ⟨p,Std.le_trans q yz⟩)
  · exact l t (.inr ⟨Std.le_trans xy p,q⟩)

/-- Distinct cells are disjoint, including their actual endpoints. -/
theorem statusCell.same (h : statusCell T S V a x) (g : statusCell T S V b x) :
    statusCell T S V a = statusCell T S V b := by
  funext y
  have k := h.trans g.symm
  exact propext ⟨k.symm.trans,k.trans⟩

theorem statusCell.cover (T : Copy P X → Option (Copy P X)) (S : Strip X P X)
    (V : X → Prop) (x : X) : (∃ a, statusCell T S V a x) ↔ V x ∧ S.dom x := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h.point.1,h.point.2.1⟩
  · exact fun h => ⟨x,statusCell.self_iff.mpr h⟩

theorem statusCell.uniform (T : Copy P X → Option (Copy P X)) (S : Strip X P X)
    (V : X → Prop) (a : X) : Uniform T S (statusCell T S V a) := by
  intro t u p _ q _ i le
  have e := congrFun (p.point.2.2.trans q.point.2.2.symm) ⟨i,by omega⟩
  exact Iff.of_eq (congrArg (fun k : Bool × Bool × Prop => k.2.2) e)

theorem statusCell.dichotomy (T : Copy P X → Option (Copy P X)) (S : Strip X P X)
    (V : X → Prop) (a : X) :
    Intact T S (statusCell T S V a) ∨ Broken T S (statusCell T S V a) :=
  (statusCell.uniform T S V a).dichotomy

omit [Std.IsLinearOrder X] in
/-- No proper convex homogeneous enlargement inside V exists. -/
theorem statusCell.maximal {U : X → Prop} (cv : ConvexI U) (atA : U a)
    (sub : ∀ t, U t → V t ∧ S.dom t)
    (constant : ∀ t, U t → rowStatus T S t = rowStatus T S a)
    (hx : U x) : statusCell T S V a x := by
  intro z l
  have hz := l.elim (fun h => cv atA hx h.1 h.2) (fun h => cv hx atA h.1 h.2)
  exact ⟨(sub z hz).1,(sub z hz).2,constant z hz⟩

theorem statusCell.disjoint (ne : statusCell T S V a ≠ statusCell T S V b)
    (h : statusCell T S V a x) : ¬ statusCell T S V b x :=
  fun g => ne (h.same g)

end MISR.Walk.Overlay.Cyclic
