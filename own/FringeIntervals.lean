module
public import FringeList

/-! # Full source, target and pending domains

The projections use every point of the clipped graph. Only the decision
to keep a slice uses an actual witness. The separation theorem compares
the source of any pair with the target of any other pair of that slice.
-/
@[expose] public section
namespace MISR.Walk.Marked.Charts
open Overlay Lean.Grind
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (actual : List {t // H.cell s t}) (res : Fin m)


def Source (w : A.Key c actual res) (x : X) := ∃ y, A.Slice c actual res w x y

def Target (w : A.Key c actual res) (y : X) := ∃ x, A.Slice c actual res w x y

def Domain (w : A.Key c actual res) (t : X) :=
  ∃ h : H.cell s t, A.Slice c actual res w (H.coordinate j false t h) (H.coordinate j true t h)

theorem source_iff (w : A.Key c actual res) (x : X) :
    A.Source c actual res w x ↔ A.Base c actual res w.1 x ∧ A.rank c x = w.2 := by
  constructor
  · rintro ⟨y,a,h⟩
    exact ⟨⟨y,a⟩,h⟩
  · rintro ⟨⟨y,a⟩,h⟩
    exact ⟨y,a,h⟩

theorem graph_iff (w : A.Key c actual res) (x y : X) :
    A.Slice c actual res w x y ↔ A.Source c actual res w x ∧ (A.line c).map false x = y := by
  constructor
  · exact fun h => ⟨⟨y,h⟩,h.1.2.1.2⟩
  · rintro ⟨⟨v,h⟩,e⟩
    have eq : v = y := h.1.2.1.2.symm.trans e
    exact eq ▸ h

theorem target_iff (w : A.Key c actual res) (y : X) :
    A.Target c actual res w y ↔ A.Source c actual res w ((A.line c).map true y) := by
  constructor
  · rintro ⟨x,h⟩
    have e := h.1.2.1.2
    rw [← e,show (A.line c).map true ((A.line c).map false x) = x from (A.line c).inv false x]
    exact ⟨y,h⟩
  · exact fun h => ⟨_,(A.graph_iff c actual res w _ _).mpr ⟨h,(A.line c).inv true y⟩⟩

theorem source_convex (w : A.Key c actual res) : ConvexI (A.Source c actual res w) := by
  intro x y z hx hz xy yz
  obtain ⟨ax,rx⟩ := (A.source_iff c actual res w x).mp hx
  obtain ⟨az,rz⟩ := (A.source_iff c actual res w z).mp hz
  have l := A.rank_mono c x y xy
  have r := A.rank_mono c y z yz
  exact (A.source_iff c actual res w y).mpr
    ⟨A.base_convex c actual res w.1 ax az xy yz,by omega⟩

theorem target_convex (w : A.Key c actual res) : ConvexI (A.Target c actual res w) := by
  intro x y z hx hz xy yz
  exact (A.target_iff c actual res w y).mpr (A.source_convex c actual res w
    ((A.target_iff c actual res w x).mp hx) ((A.target_iff c actual res w z).mp hz)
    (((A.line c).le true x y).mpr xy) (((A.line c).le true y z).mpr yz))

theorem domain_sub (w : A.Key c actual res) (t : X) (h : A.Domain c actual res w t) :
    H.cell s t := by
  obtain ⟨a,_⟩ := h
  exact a

theorem domain_iff (w : A.Key c actual res) {t : X} (h : H.cell s t) :
    A.Domain c actual res w t ↔ A.Source c actual res w (H.coordinate j false t h) := by
  constructor
  · rintro ⟨_,e⟩
    exact ⟨_,e⟩
  · exact fun hx => ⟨h,(A.graph_iff c actual res w _ _).mpr ⟨hx,A.actual_step c ⟨t,h⟩⟩⟩

theorem domain_convex (w : A.Key c actual res) : ConvexI (A.Domain c actual res w) := by
  intro x y z hx hz xy yz
  have ax := A.domain_sub c actual res w _ hx
  have az := A.domain_sub c actual res w _ hz
  have ay := H.cell_convex s ax az xy yz
  have p := (A.domain_iff c actual res w ax).mp hx
  have q := (A.domain_iff c actual res w az).mp hz
  apply (A.domain_iff c actual res w ay).mpr
  rcases H.coordinate_order s j false with up|dn
  · exact A.source_convex c actual res w p q (up x y ax ay xy) (up y z ay az yz)
  · exact A.source_convex c actual res w q p (dn y z ay az yz) (dn x y ax ay xy)

theorem disjoint (w : A.Key c actual res) (z : X) :
    ¬ (A.Source c actual res w z ∧ A.Target c actual res w z) := by
  rintro ⟨⟨_,a⟩,⟨_,b⟩⟩
  exact A.across_disjoint c actual res a.1 b.1 rfl

theorem domain_separate (w : A.Key c actual res) (t u : X)
    (h : A.Domain c actual res w t) (k : A.Domain c actual res w u) :
    H.coordinate j false t (A.domain_sub c actual res w _ h) ≠
      H.coordinate j true u (A.domain_sub c actual res w _ k) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact A.across_disjoint c actual res a.1 b.1

theorem domain_unique {w d : A.Key c actual res} {t : X}
    (h : A.Domain c actual res w t) (k : A.Domain c actual res d t) : w = d := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact A.slice_unique c actual res a b

theorem retained_iff (w : A.Key c actual res) :
    w ∈ A.restrictions c actual res ↔ ∃ t ∈ actual, A.Domain c actual res w t.val := by
  rw [(A.restrictions_spec c actual res).2.2]
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨t,h,t.property,g⟩
  · rintro ⟨t,h,_,g⟩
    exact ⟨t,h,g⟩

end MISR.Walk.Marked.Charts
