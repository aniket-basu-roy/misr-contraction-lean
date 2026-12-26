module
public import Simultaneous
public import Priority

/-! # Pointwise competition in the updated system

No conflict list or degree bound is supplied. A conflict is between
distinct physical terminal slots on one current path, including length
zero. We allow the two pair arguments to be equal in the definition.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
open Priority
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

variable {W : Policy J X m N} {k j : Fin m} {p d f : B.Point}
  {r s t : Bool} {a b : B.Atom} {π : List B.Atom}

/-- Unused ends of old paths, after all scheduled interior additions. -/
def End (B : Plan J X m L) (W : Policy J X m N) (k : Fin m) (z : Copy P X) :=
  (∃ l, (L k.val).terminalAt l z) ∧ ∀ a w, ¬ B.Link W k a z w

def Opposite (B : Plan J X m L) (W : Policy J X m N) (k : Fin m) (z w : Copy P X) :=
  B.End W k z ∧ B.End W k w ∧ z ≠ w ∧ B.Reach W k z w

theorem Point.end_after (p : B.Point) (W : Policy J X m N) (k : Fin m) (r : Bool) :
    B.End W k (p.tip r) :=
  ⟨⟨_,p.incident k r⟩,fun a _ e => p.outside r a e.left⟩

theorem opposite_iff :
    B.Opposite W k (p.tip r) (d.tip s) ↔ (L k.val).Across (p.tip r) (d.tip s) := by
  constructor
  · rintro ⟨_,_,ne,h⟩
    exact ((Layer.Together.iff_ends (p.incident k r) (d.incident k s)).mp
      ((p.unchanged r k W _).mp h)).resolve_left ne
  · exact fun h => ⟨p.end_after W k r,d.end_after W k s,h.ne,.old h.together⟩

theorem Opposite.symm {z w : Copy P X} (h : B.Opposite W k z w) : B.Opposite W k w z :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,h.2.2.2.symm⟩

theorem Opposite.different (h : B.Opposite W k (p.tip r) (d.tip s)) : p.atom ≠ d.atom :=
  Point.different (k:=k) (opposite_iff.mp h)

/-- A given leg has at most one competing *pair*, across all versions. -/
theorem one_per_end (h : B.Opposite W k (p.tip r) (d.tip s))
    (g : B.Opposite W j (p.tip r) (f.tip t)) : d = f ∧ s = t :=
  Point.unique ((opposite_iff.mp h).unique (opposite_iff.mp g) (d.free s) (f.free t))

def Faces (W : Policy J X m N) (p : B.Point) (r : Bool) (a : B.Atom) :=
  ∃ (d : B.Point) (s : Bool) (k : Fin m), d.atom = a ∧ B.Opposite W k (p.tip r) (d.tip s)

def Rival (W : Policy J X m N) (p : B.Point) (a : B.Atom) := ∃ r, Faces W p r a

theorem Faces.unique (h : Faces W p r a) (g : Faces W p r b) : a = b := by
  obtain ⟨d,s,k,rfl,h⟩ := h
  obtain ⟨f,t,j,rfl,g⟩ := g
  exact congrArg Point.atom (one_per_end h g).1

theorem no_self (W : Policy J X m N) (p : B.Point) : ¬ Rival W p p.atom := by
  rintro ⟨_,_,_,_,e,h⟩
  exact h.different e.symm

theorem two_rivals (W : Policy J X m N) (p : B.Point) :
    ∀ x y z, Rival W p x → Rival W p y → Rival W p z → x = y ∨ x = z ∨ y = z := by
  rintro x y z ⟨r,h⟩ ⟨s,g⟩ ⟨t,f⟩
  cases r <;> cases s <;> cases t <;>
    first | exact Or.inl (h.unique g) | exact Or.inr (Or.inl (h.unique f)) |
      exact Or.inr (Or.inr (g.unique f))

def Selected (W : Policy J X m N) (π : List B.Atom) (p : B.Point) :=
  Wins π p.atom (Rival W p)

theorem Selected.exclusive (h : Selected W π p) (g : Selected W π d) :
    ¬ B.Opposite W k (p.tip r) (d.tip s) := by
  intro e
  exact asymmetric (h d.atom ⟨r,d,s,k,rfl,e⟩) (g p.atom ⟨s,p,r,k,rfl,e.symm⟩)

/-- Even two different parameters of a selected atom cannot touch one
current path. The conclusion also distinguishes both ends of one pair. -/
theorem Selected.path_unique (h : Selected W π p) (g : Selected W π d)
    (e : B.Reach W k (p.tip r) (d.tip s)) : p = d ∧ r = s := by
  by_cases eq : p.tip r = d.tip s
  · exact Point.unique eq
  · exact (h.exclusive g (k:=k) (r:=r) (s:=s)
      ⟨p.end_after W k r,d.end_after W k s,eq,e⟩).elim

theorem distinct_paths (p : B.Point) (W : Policy J X m N) (k : Fin m) :
    ¬ B.Reach W k (p.tip false) (p.tip true) := by
  intro h
  have ne : p.tip false ≠ p.tip true := fun e => Bool.false_ne_true (Point.unique e).2
  have g : B.Opposite W k (p.tip false) (p.tip true) :=
    ⟨p.end_after W k false,p.end_after W k true,ne,h⟩
  exact g.different rfl

/-- The exact finite probability statement in integer arithmetic. -/
theorem probability (W : Policy J X m N) (atoms : List B.Atom)
    (nd : atoms.Nodup) (all : ∀ a, a ∈ atoms) (p : B.Point) :
    (rivals atoms (Rival W p)).length ≤ 2 ∧
    0 < (orders atoms).length ∧
    (orders atoms).length = ((rivals atoms (Rival W p)).length + 1) *
      winsCount atoms p.atom (Rival W p) ∧
    (orders atoms).length ≤ 3 * winsCount atoms p.atom (Rival W p) := by
  have h := third atoms nd all p.atom (Rival W p) (no_self W p) (two_rivals W p)
  exact ⟨two_bound atoms nd _ (two_rivals W p),h.1,
    exact_count atoms nd all _ _ (no_self W p),h.2⟩

/-- The population is chosen once for all versions, masks and points. -/
theorem simultaneous_selection (B : Plan J X m L)
    (inputs : List J) (all : ∀ i, i ∈ inputs) :
    ∃ atoms : List B.Atom, atoms.Nodup ∧ (∀ a, a ∈ atoms) ∧
      0 < (orders atoms).length ∧ ∀ W : Policy J X m N,
      (∀ p : B.Point, (rivals atoms (Rival W p)).length ≤ 2 ∧
         (orders atoms).length ≤ 3 * winsCount atoms p.atom (Rival W p)) ∧
      (∀ π ∈ orders atoms, ∀ p d : B.Point, Selected W π p → Selected W π d →
        ∀ k r s, B.Reach W k (p.tip r) (d.tip s) → p = d ∧ r = s) := by
  obtain ⟨atoms,nd,full⟩ := B.population inputs all
  refine ⟨atoms,nd,full,positive atoms,fun W => ⟨?_,?_⟩⟩
  · intro p
    have h := probability W atoms nd full p
    exact ⟨h.1,h.2.2.2⟩
  · exact fun _ _ _ _ h g _ _ _ e => h.path_unique g e

end MISR.Walk.Overlay.Plan
