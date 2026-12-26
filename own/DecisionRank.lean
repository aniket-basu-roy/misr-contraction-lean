module
public import Intervals

/-! # A bounded rank for simultaneous interval observations

For each observation on the original parameter, remember whether the
interval has yet to be reached, is present, or has already been passed.
The state respects the actual boundary convention. An empty interval
contributes zero. At a singleton both changes can occur at one location.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {X A : Type} [LE X] [Std.IsLinearOrder X]

open scoped Classical

noncomputable def intervalState (I : X → Prop) (x : X) : Nat :=
  if I x then 1 else if ∃ t, I t ∧ t ≤ x then 2 else 0

omit [Std.IsLinearOrder X] in
theorem intervalState_bound (I : X → Prop) (x : X) : intervalState I x ≤ 2 := by
  unfold intervalState
  split
  · decide
  · split <;> decide

omit [Std.IsLinearOrder X] in
theorem intervalState_one (I : X → Prop) (x : X) :
    intervalState I x = 1 ↔ I x := by
  unfold intervalState
  split
  · next h => exact iff_of_true rfl h
  · next h => split <;> simp [h]

theorem intervalState_mono {I : X → Prop} (conv : ConvexI I) {x y : X} (xy : x ≤ y) :
    intervalState I x ≤ intervalState I y := by
  by_cases existsLeft : ∃ t, I t ∧ t ≤ x
  · obtain ⟨t,ht,tx⟩ := existsLeft
    by_cases hy : I y
    · rw [(intervalState_one I y).mpr hy,(intervalState_one I x).mpr (conv ht hy tx xy)]
      exact Nat.le_refl _
    · have ey : ∃ t, I t ∧ t ≤ y := ⟨_,ht,Std.le_trans tx xy⟩
      simpa only [intervalState,ite_eq_right hy,ite_eq_left ey] using intervalState_bound I x
  · have nx : ¬ I x := fun h => existsLeft ⟨x,h,Std.le_refl _⟩
    rw [intervalState,ite_eq_right nx,ite_eq_right existsLeft]
    exact Nat.zero_le _

omit [Std.IsLinearOrder X] in
theorem rank_convex {D : X → Prop} (d : ConvexI D) {r : X → Nat}
    (mono : ∀ x y, x ≤ y → r x ≤ r y) (k : Nat) :
    ConvexI (fun x => D x ∧ r x = k) := by
  rintro x y z ⟨dx,hx⟩ ⟨dz,hz⟩ xy yz
  exact ⟨d dx dz xy yz,Nat.le_antisymm (Nat.le_trans (mono y z yz) (Nat.le_of_eq hz))
    (Nat.le_trans (Nat.le_of_eq hx.symm) (mono x y xy))⟩

/-- The rank is the sum of all states. On a line, each summand is
nondecreasing, so cancellation of changes is impossible. -/
theorem decision_rank_cells (D : X → Prop) (d : ConvexI D)
    (l : List A) (H : A → X → Prop) (conv : ∀ a, ConvexI (H a)) :
    ∃ r : X → Nat, (∀ x, r x ≤ 2*l.length) ∧
      (∀ x y, x ≤ y → r x ≤ r y) ∧
      (∀ x y, D x → D y → r x = r y → ∀ a ∈ l, H a x ↔ H a y) ∧
      ∀ k, ConvexI (fun x => D x ∧ r x = k) := by
  induction l with
  | nil =>
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun _ _ _ => Nat.le_refl _,
      by simp,rank_convex d (r:=fun _ => 0) (fun _ _ _ => Nat.le_refl _)⟩
  | cons a l ih =>
    obtain ⟨r,b,m,ok,_⟩ := ih
    let v := intervalState (H a)
    have up : ∀ x y, x ≤ y → v x ≤ v y := fun _ _ h => intervalState_mono (conv a) h
    let u := fun x => v x + r x
    have inc : ∀ x y, x ≤ y → u x ≤ u y :=
      fun x y h => Nat.add_le_add (up x y h) (m x y h)
    refine ⟨u,?_,inc,?_,rank_convex d inc⟩
    · intro x
      exact Nat.le_trans (Nat.add_le_add (intervalState_bound _ _) (b x))
        (by simp [Nat.mul_add,Nat.add_comm])
    · intro x y dx dy e
      have keep : v x = v y ∧ r x = r y := by
        change v x + r x = v y + r y at e
        rcases (Std.le_total : x ≤ y ∨ y ≤ x) with h|h
        · have := up x y h
          have := m x y h
          omega
        · have := up y x h
          have := m y x h
          omega
      intro z hz
      rcases List.mem_cons.mp hz with h|h
      · subst z
        rw [← intervalState_one (H a) x,← intervalState_one (H a) y]
        exact iff_of_eq (congrArg (fun n => n = 1) keep.1)
      · exact ok x y dx dy keep.2 z h

theorem decision_rank (D : X → Prop) (d : ConvexI D)
    (l : List A) (H : A → X → Prop) (conv : ∀ a, ConvexI (H a)) :
    ∃ r : X → Nat, (∀ x, r x ≤ 2*l.length) ∧ (∀ x y, x ≤ y → r x ≤ r y) ∧
      (∀ x y, D x → D y → r x = r y → ∀ a ∈ l, H a x ↔ H a y) := by
  obtain ⟨r,b,m,h,_⟩ := decision_rank_cells D d l H conv
  exact ⟨r,b,m,h⟩

omit [Std.IsLinearOrder X] in
/-- The two gaps beside a singleton have the same negative observation
but cannot be amalgamated into one interval. -/
theorem singleton_states (a : X) (x : X) :
    intervalState (fun t => t = a) x =
      if x = a then 1 else if a ≤ x then 2 else 0 := by
  simp [intervalState]

theorem singleton_split :
    let I := fun x : Nat => x ≤ 1 ∧ 1 ≤ x
    ConvexI I ∧ intervalState I 0 = 0 ∧ intervalState I 1 = 1 ∧
      intervalState I 2 = 2 ∧ ¬ ConvexI (fun x => ¬ I x) := by
  intro I
  have e : I = (fun x => x = 1) := by
    funext x
    apply propext
    unfold I
    omega
  rw [e]
  refine ⟨point_convex _,?_,?_,?_,?_⟩
  · simp [singleton_states]
  · simp [singleton_states]
  · simp [singleton_states]
  · intro bad
    exact bad (x:=0) (y:=1) (z:=2) (by decide) (by decide) (by decide) (by decide) rfl

/-- Reversing the parameter takes the open-closed interval (0,2]
to [0,2). At 2 the negative observation must already be recorded. -/
theorem reversed_gap :
    let H := fun x : Int => interval 0 2 false true (2 - x)
    ConvexI H ∧ intervalState H (-1) = 0 ∧ intervalState H 0 = 1 ∧
      intervalState H 1 = 1 ∧ intervalState H 2 = 2 := by
  intro H
  have mem (x : Int) : H x ↔ 0 ≤ x ∧ x < 2 := by
    simp only [H,interval,ite_true,Bool.false_eq_true,ite_false]
    omega
  refine ⟨?_,?_,(intervalState_one _ _).mpr ((mem _).mpr (by decide)),
    (intervalState_one _ _).mpr ((mem _).mpr (by decide)),?_⟩
  · intro x y z hx hz xy yz
    rw [mem] at hx hz ⊢
    omega
  · have n : ¬ ∃ t, H t ∧ t ≤ -1 := by
      rintro ⟨t,h,e⟩
      rw [mem] at h
      omega
    rw [intervalState,ite_eq_right (show ¬ H (-1) by rw [mem]; decide),ite_eq_right n]
  · have p : ∃ t, H t ∧ t ≤ 2 := ⟨0,(mem 0).mpr (by decide),by decide⟩
    rw [intervalState,ite_eq_right (show ¬ H 2 by rw [mem]; decide),ite_eq_left p]

end MISR.Walk.Overlay
