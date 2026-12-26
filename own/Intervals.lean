module
public import Span

/-!
# Intervals and finite signatures for the initial overlay

Explicit membership predicates keep the boundary convention of each
row. Both orientations of a pending map are allowed.
-/
@[expose] public section
namespace MISR.Walk.Overlay

def ConvexI {X : Type} [LE X] (D : X → Prop) :=
  ∀ ⦃x y z : X⦄, D x → D z → x ≤ y → y ≤ z → D y

def Oriented {X Y : Type} [LE X] [LE Y] (D : X → Prop) (f : X → Y) :=
  (∀ ⦃x y⦄, D x → D y → x ≤ y → f x ≤ f y) ∨
  (∀ ⦃x y⦄, D x → D y → x ≤ y → f y ≤ f x)

theorem pull_interval {X Y : Type} [LE X] [LE Y] {D : X → Prop} {E : Y → Prop}
    {f : X → Y} (d : ConvexI D) (e : ConvexI E) (h : Oriented D f) :
    ConvexI (fun x => D x ∧ E (f x)) := by
  rintro x y z ⟨hx,fx⟩ ⟨hz,fz⟩ xy yz
  have hy := d hx hz xy yz
  refine ⟨hy,?_⟩
  rcases h with inc | dec
  · exact e fx fz (inc hx hy xy) (inc hy hz yz)
  · exact e fz fx (dec hy hz yz) (dec hx hy xy)

/-- Include either, both, or neither end. -/
def interval {X : Type} [LE X] [LT X] (a b : X) (lc rc : Bool) (x : X) : Prop :=
  (if lc then a ≤ x else a < x) ∧ (if rc then x ≤ b else x < b)

theorem interval_convex {X : Type} [LE X] [LT X] [Std.IsPreorder X]
    [Std.LawfulOrderLT X] (a b : X) (lc rc : Bool) :
    ConvexI (interval a b lc rc) := by
  rintro x y z ⟨l,_⟩ ⟨_,r⟩ xy yz
  constructor
  · split at l
    · next h => rw [ite_eq_left h]; exact Std.le_trans l xy
    · next h => rw [ite_eq_right h]; exact Std.lt_of_lt_of_le l xy
  · split at r
    · next h => rw [ite_eq_left h]; exact Std.le_trans yz r
    · next h => rw [ite_eq_right h]; exact Std.lt_of_le_of_lt yz r

theorem point_convex {X : Type} [LE X] [Std.IsLinearOrder X] (a : X) :
    ConvexI (fun x => x = a) := by
  rintro x y z rfl hx xy yz
  rw [hx] at yz
  exact Std.le_antisymm yz xy

theorem interval_equal_ends {X : Type} [LE X] [LT X] [Std.IsLinearOrder X]
    [Std.LawfulOrderLT X] (a x : X) (lc rc : Bool) :
    interval a a lc rc x ↔ lc = true ∧ rc = true ∧ x = a := by
  constructor
  · rintro ⟨l,r⟩
    cases lc <;> cases rc <;> simp only [ite_true, Bool.false_eq_true, ite_false,
      Std.LawfulOrderLT.lt_iff] at l r
    · exact False.elim (l.2 r.1)
    · exact False.elim (l.2 r)
    · exact False.elim (r.2 l)
    · exact ⟨rfl,rfl,Std.le_antisymm r l⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨Std.le_refl _,Std.le_refl _⟩

/-- A decreasing parametrization swaps endpoint inclusion flags. -/
theorem reverse_interval {X Y : Type} [LE X] [LT X] [LE Y] [LT Y]
    [Std.LawfulOrderLT X] [Std.LawfulOrderLT Y] (g : X → Y)
    (reflects : ∀ a b, g b ≤ g a ↔ a ≤ b) (a b x : X) (lc rc : Bool) :
    interval (g b) (g a) rc lc (g x) ↔ interval a b lc rc x := by
  have strict (p q : X) : g q < g p ↔ p < q := by
    rw [Std.LawfulOrderLT.lt_iff, Std.LawfulOrderLT.lt_iff, reflects, reflects]
  cases lc <;> cases rc <;> simp [interval, strict, reflects, and_comm]

/-- A listing for the finite candidate signatures. It can have duplicate
or empty candidates, and is not a bound on the number of nonempty atoms. -/
def signatures {L : Type} (rows : List L) : (n : Nat) → List (Fin n → Bool → L)
  | 0 => [Fin.elim0]
  | n+1 => rows.flatMap fun a => rows.flatMap fun b =>
    (signatures rows n).map (fun s =>
      Fin.cases (motive := fun _ => Bool → L) (fun r => if r then b else a) s)

theorem mem_signatures {L : Type} (rows : List L) {n : Nat} (s : Fin n → Bool → L) :
    s ∈ signatures rows n ↔ ∀ j r, s j r ∈ rows := by
  induction n with
  | zero =>
    have eq : s = Fin.elim0 := by funext j; exact Fin.elim0 j
    exact ⟨fun _ j => Fin.elim0 j, fun _ => by simp [signatures, eq]⟩
  | succ n ih =>
    rw [signatures]
    constructor
    · intro h
      obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      intro j r
      cases j using Fin.cases with
      | zero => cases r <;> simp [ha,hb]
      | succ j => exact (ih t).mp ht j r
    · intro h
      refine List.mem_flatMap.mpr ⟨s 0 false,h _ _,List.mem_flatMap.mpr ⟨s 0 true,h _ _,
        List.mem_map.mpr ⟨fun j => s j.succ,(ih _).mpr (fun j => h _),?_⟩⟩⟩
      funext j r
      cases j using Fin.cases with
      | zero => cases r <;> rfl
      | succ => rfl

theorem signature_list {L : Type} (rows : List L) (n : Nat) :
    ∃ choices : List (Fin n → Bool → L), ∀ s : Fin n → Bool → L,
      (∀ j r, s j r ∈ rows) → s ∈ choices :=
  ⟨signatures rows n,fun s => (mem_signatures rows s).mpr⟩

end MISR.Walk.Overlay
