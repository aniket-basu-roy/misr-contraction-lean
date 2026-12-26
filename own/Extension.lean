module
public import LineCore

/-! # An order isomorphism of bounded intervals extends by translations.
The endpoints are constructed as infima and suprema. They need not be members. -/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay
open Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

def Bounded (D : X → Prop) := ∃ a b, ∀ x, D x → a ≤ x ∧ x ≤ b

structure Ends (D : X → Prop) where
  lo : X
  hi : X
  point : ∃ x, D x
  bot : ∀ z, z ≤ lo ↔ ∀ x, D x → z ≤ x
  top : ∀ z, hi ≤ z ↔ ∀ x, D x → x ≤ z
  convex : ConvexI D

namespace Ends
variable {D : X → Prop}

omit [LT X] [Std.LawfulOrderLT X] in
theorem existence (c : Complete X) (bd : Bounded D)
    (point : ∃ x, D x) (conv : ConvexI D) : Nonempty (Ends D) := by
  obtain ⟨a,b,h⟩ := bd
  obtain ⟨t,u,v⟩ := c D point ⟨b,fun x p => (h x p).2⟩
  let low := fun z => ∀ x, D x → z ≤ x
  obtain ⟨p,hp⟩ := point
  obtain ⟨l,g,k⟩ := c low ⟨a,fun x dx => (h x dx).1⟩ ⟨p,fun _ ha => ha p hp⟩
  exact ⟨⟨l,t,⟨p,hp⟩,fun z => ⟨fun zl x dx =>
    Std.le_trans zl (k x (fun _ ha => ha x dx)),g z⟩,
    fun z => ⟨fun tz x dx => Std.le_trans (u x dx) tz,v z⟩,conv⟩⟩

variable (d : Ends D)
omit [LT X] [Std.LawfulOrderLT X] in
theorem bounds {x : X} (h : D x) : d.lo ≤ x ∧ x ≤ d.hi :=
  ⟨(d.bot d.lo).mp (Std.le_refl _) x h,(d.top d.hi).mp (Std.le_refl _) x h⟩

omit [LT X] [Std.LawfulOrderLT X] in
theorem ordered : d.lo ≤ d.hi := by
  obtain ⟨_,h⟩ := d.point
  exact Std.le_trans (d.bounds h).1 (d.bounds h).2

theorem inner {x : X} (l : d.lo < x) (r : x < d.hi) : D x := by
  have below : ∃ z, D z ∧ z ≤ x := by
    apply Classical.byContradiction
    intro n
    apply (Std.not_le.mpr l)
    apply (d.bot x).mpr
    intro z h
    exact (Std.le_total (a:=x) (b:=z)).resolve_right (fun a => n ⟨z,h,a⟩)
  have above : ∃ z, D z ∧ x ≤ z := by
    apply Classical.byContradiction
    intro n
    apply (Std.not_le.mpr r)
    apply (d.top x).mpr
    intro z h
    exact (Std.le_total (a:=z) (b:=x)).resolve_right (fun a => n ⟨z,h,a⟩)
  obtain ⟨a,ha,ax⟩ := below
  obtain ⟨b,hb,xb⟩ := above
  exact d.convex ha hb ax xb
end Ends

/-- An interval bijection stored in both directions. -/
structure Window (X : Type) [LE X] where
  dom : Bool → X → Prop
  side : ∀ r, Ends (dom r)
  f : Bool → X → X
  into : ∀ r x, dom r x → dom (!r) (f r x)
  order : ∀ r x y, dom r x → dom r y → (f r x ≤ f r y ↔ x ≤ y)
  back : ∀ r x, dom r x → f (!r) (f r x) = x

namespace Window
variable (W : Window X)

def low (r : Bool) := (W.side r).lo
def high (r : Bool) := (W.side r).hi

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem min_iff (r : Bool) {x : X} (hx : W.dom r x) :
    W.f r x ≤ W.low (!r) ↔ x ≤ W.low r := by
  rw [low,low,(W.side (!r)).bot,(W.side r).bot]
  constructor
  · exact fun h z hz => (W.order r x z hx hz).mp (h _ (W.into r z hz))
  · intro h z hz
    have a := W.into (!r) z hz
    rw [Bool.not_not] at a
    have e := W.back (!r) z hz
    rw [Bool.not_not] at e
    exact e ▸ (W.order r x _ hx a).mpr (h _ a)

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem max_iff (r : Bool) {x : X} (hx : W.dom r x) :
    W.high (!r) ≤ W.f r x ↔ W.high r ≤ x := by
  rw [high,high,(W.side (!r)).top,(W.side r).top]
  constructor
  · exact fun h z hz => (W.order r z x hz hx).mp (h _ (W.into r z hz))
  · intro h z hz
    have a := W.into (!r) z hz
    rw [Bool.not_not] at a
    have e := W.back (!r) z hz
    rw [Bool.not_not] at e
    exact e ▸ (W.order r _ x a hx).mpr (h _ a)

omit [LT X] [Std.LawfulOrderLT X] in
theorem collapse (r : Bool) (h : W.high r ≤ W.low r) :
    W.high (!r) = W.low (!r) := by
  obtain ⟨x,hx⟩ := (W.side r).point
  have a := (W.side r).bounds hx
  exact Std.le_antisymm (Std.le_trans
    ((W.max_iff r hx).mpr (Std.le_trans h a.1))
    ((W.min_iff r hx).mpr (Std.le_trans a.2 h))) (W.side (!r)).ordered

theorem middle (r : Bool) {x : X} (a : W.low r < x) (b : x < W.high r) :
    W.low (!r) < W.f r x ∧ W.f r x < W.high (!r) := by
  have hx := (W.side r).inner a b
  exact ⟨Std.not_le.mp (fun h => Std.not_le.mpr a ((W.min_iff r hx).mp h)),
    Std.not_le.mp (fun h => Std.not_le.mpr b ((W.max_iff r hx).mp h))⟩

variable [Field X] [OrderedRing X]

noncomputable def extend (r : Bool) (x : X) : X := by
  classical
  exact if x ≤ W.low r then x + (W.low (!r) - W.low r)
    else if W.high r ≤ x then x + (W.high (!r) - W.high r) else W.f r x

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem left (r : Bool) {x : X} (h : x ≤ W.low r) :
    W.extend r x = x + (W.low (!r) - W.low r) := by
  simp [extend,h]

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem right (r : Bool) {x : X} (h : W.high r ≤ x) :
    W.extend r x = x + (W.high (!r) - W.high r) := by
  by_cases hx : x ≤ W.low r
  · have c := W.collapse r (Std.le_trans h hx)
    have d : W.high r = W.low r := Std.le_antisymm (Std.le_trans h hx) (W.side r).ordered
    rw [W.left r hx,c,d]
  · simp [extend,hx,h]

omit [OrderedRing X] in
theorem center (r : Bool) {x : X} (a : W.low r < x) (b : x < W.high r) :
    W.extend r x = W.f r x := by
  simp [extend,Std.not_le.mpr a,Std.not_le.mpr b]

theorem agree (r : Bool) {x : X} (hx : W.dom r x) : W.extend r x = W.f r x := by
  have a : W.low r ≤ x ∧ x ≤ W.high r := (W.side r).bounds hx
  have b : W.low (!r) ≤ W.f r x ∧ W.f r x ≤ W.high (!r) := (W.side (!r)).bounds (W.into r x hx)
  by_cases h : x ≤ W.low r
  · have eq := Std.le_antisymm ((W.min_iff r hx).mpr h) b.1
    rw [W.left r h,eq]
    grind
  by_cases k : W.high r ≤ x
  · have eq := Std.le_antisymm b.2 ((W.max_iff r hx).mpr k)
    rw [W.right r k,eq]
    grind
  exact W.center r (Std.not_le.mp h) (Std.not_le.mp k)

theorem inv (r : Bool) (x : X) : W.extend (!r) (W.extend r x) = x := by
  by_cases h : x ≤ W.low r
  · have l : x + (W.low (!r) - W.low r) ≤ W.low (!r) := by grind
    rw [W.left r h,W.left (!r) l,Bool.not_not]
    grind
  by_cases k : W.high r ≤ x
  · have l : W.high (!r) ≤ x + (W.high (!r) - W.high r) := by grind
    rw [W.right r k,W.right (!r) l,Bool.not_not]
    grind
  have a := Std.not_le.mp h
  have b := Std.not_le.mp k
  have p := W.middle r a b
  rw [W.center r a b,W.center (!r) p.1 p.2]
  exact W.back r x ((W.side r).inner a b)

theorem increasing (r : Bool) {x y : X} (xy : x ≤ y) : W.extend r x ≤ W.extend r y := by
  have lowhigh : W.low (!r) ≤ W.high (!r) := (W.side (!r)).ordered
  by_cases l : y ≤ W.low r
  · rw [W.left r l, W.left r (Std.le_trans xy l)]
    exact OrderedAdd.add_le_left xy _
  by_cases h : W.high r ≤ x
  · rw [W.right r h, W.right r (Std.le_trans h xy)]
    exact OrderedAdd.add_le_left xy _
  by_cases a : x ≤ W.low r
  · rw [W.left r a]
    by_cases b : W.high r ≤ y
    · rw [W.right r b]
      grind
    · have u := W.middle r (Std.not_le.mp l) (Std.not_le.mp b)
      rw [W.center r (Std.not_le.mp l) (Std.not_le.mp b)]
      grind
  have p := Std.not_le.mp a
  have q := Std.not_le.mp h
  rw [W.center r p q]
  by_cases b : W.high r ≤ y
  · have u := W.middle r p q
    rw [W.right r b]
    grind
  rw [W.center r (Std.not_le.mp l) (Std.not_le.mp b)]
  exact (W.order r x y ((W.side r).inner p q)
    ((W.side r).inner (Std.not_le.mp l) (Std.not_le.mp b))).mpr xy

noncomputable def auto : Auto X where
  map := W.extend
  inv := W.inv
  mono r x y := by
    simp only [← Std.not_le]
    apply not_congr
    refine ⟨fun h => ?_, W.increasing r⟩
    have a := W.increasing (!r) h
    rwa [W.inv,W.inv] at a

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem low_eq (r : Bool) : W.extend r (W.low r) = W.low (!r) := by
  rw [W.left r (Std.le_refl _)]
  grind

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem high_eq (r : Bool) : W.extend r (W.high r) = W.high (!r) := by
  rw [W.right r (Std.le_refl _)]
  grind

end Window
end MISR.Walk.Marked
