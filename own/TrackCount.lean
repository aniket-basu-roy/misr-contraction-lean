module
public import Intervals

/-! # Counting intersections on an arbitrary set of tracks

Each pair of meeting intervals charges one of its two owners. The
charged interval contains, up to each witness, only points of the
other interval. No attained left endpoint is required.
-/
@[expose] public section
namespace MISR.Walk.Overlay

/-- Within D, the intersection with E is an initial segment. -/
def InitialHit {X : Type} [LE X] (D E : X → Prop) : Prop :=
  ∀ x, D x → E x → ∀ y, D y → y ≤ x → E y

theorem initial_other {X : Type} [LE X] [Std.IsLinearOrder X] {D E : X → Prop}
    (dc : ConvexI D) (ec : ConvexI E) (h : ¬ InitialHit D E) : InitialHit E D := by
  intro u eu du v ev vu
  apply Classical.byContradiction
  intro bad
  apply h
  intro x dx ex y dy yx
  rcases (Std.le_total : v ≤ y ∨ y ≤ v) with vy | yv
  · exact ec ev ex vy yx
  · exact False.elim (bad (dc dy du yv vu))

/-- Two disjoint intervals on the same track cannot both meet a fixed
interval in nonempty initial segments. -/
theorem initial_unique {X A T : Type} [LE X] [LT X] [Std.IsLinearOrder X]
    [Std.LawfulOrderLT X] {D : X → Prop} {E : A → X → Prop} {g : A → T}
    (eu : ∀ {a b x}, g a = g b → E a x → E b x → a = b)
    {a b : A} (track : g a = g b)
    (ha : InitialHit D (E a)) (hb : InitialHit D (E b))
    (ma : ∃ x, D x ∧ E a x) (mb : ∃ x, D x ∧ E b x) : a = b := by
  obtain ⟨x,dx,ax⟩ := ma
  obtain ⟨y,dy,by'⟩ := mb
  rcases Std.lt_trichotomy x y with xy|xy|yx
  · exact eu track ax (hb y dy by' x dx (Std.le_of_lt xy))
  · subst y
    exact eu track ax by'
  · exact eu track (ha x dx ax y dy (Std.le_of_lt yx)) by'

/-- The total number of pairs of meeting intervals is at most the sum
of the two family sizes. The two copies of l label the two families
independently, even when their tracks or orientations differ. -/
theorem track_count {X A T : Type} [LE X] [LT X] [Std.IsLinearOrder X]
    [Std.LawfulOrderLT X] (l : List A) (nd : l.Nodup) (f g : A → T)
    (D E : A → X → Prop) (dc : ∀ a, ConvexI (D a)) (ec : ∀ a, ConvexI (E a))
    (du : ∀ {a b x}, f a = f b → D a x → D b x → a = b)
    (eu : ∀ {a b x}, g a = g b → E a x → E b x → a = b)
    (hits : A → List A) (hn : ∀ a, (hits a).Nodup)
    (hm : ∀ a b, b ∈ hits a ↔ b ∈ l ∧ f a = g b ∧ ∃ x, D a x ∧ E b x) :
    (l.map fun a => (hits a).length).sum ≤ 2*l.length := by
  classical
  let tag : A → A → Sum A A := fun a b =>
    if InitialHit (D a) (E b) then .inl a else .inr b
  have inj {a b c d : A} (u : b ∈ hits a) (v : d ∈ hits c)
      (eq : tag a b = tag c d) : a = c ∧ b = d := by
    obtain ⟨_,ab,mab⟩ := (hm a b).mp u
    obtain ⟨_,cd,mcd⟩ := (hm c d).mp v
    unfold tag at eq
    split at eq <;> split at eq
    · next h k =>
      have ac := Sum.inl.inj eq
      subst c
      exact ⟨rfl,initial_unique (D:=D a) (E:=E) (g:=g) eu (ab.symm.trans cd) h k mab mcd⟩
    · contradiction
    · contradiction
    · next h k =>
      have bd := Sum.inr.inj eq
      subst d
      have flip {i j} (m : ∃ x, D i x ∧ E j x) : ∃ x, E j x ∧ D i x := by
        obtain ⟨x,t⟩ := m
        exact ⟨x,t.symm⟩
      exact ⟨initial_unique (D:=E b) (E:=D) (g:=f) du (ab.trans cd.symm)
        (initial_other (dc a) (ec b) h) (initial_other (dc c) (ec b) k)
        (flip mab) (flip mcd),rfl⟩
  let row := fun a => (hits a).map (tag a)
  let bills := l.flatMap row
  have distinct : bills.Nodup := by
    refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
    · intro a _
      exact List.pairwise_map.mpr (List.Pairwise.imp_of_mem
        (fun h k ne eq => ne (inj h k eq).2) (hn a))
    · refine List.Pairwise.imp ?_ nd
      intro a c ne x hx y hy eq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
      exact ne (inj hb hd eq).1
  let slots : List (Sum A A) := l.map Sum.inl ++ l.map Sum.inr
  have sub : bills ⊆ slots := by
    intro x hx
    obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hit
    apply List.mem_append.mpr
    unfold tag
    split
    · exact Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨b,((hm a b).mp hb).1,rfl⟩)
  have cap := distinct.length_le_of_subset sub
  simpa only [bills,row,List.length_flatMap,List.length_map,slots,List.length_append,
    Nat.two_mul] using cap

end MISR.Walk.Overlay

