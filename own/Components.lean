module
public import LineCore

/-!
# Components of the complement of the fixed set

A component is described by its order intervals, including both endpoints
of each tested interval. A complete linear order is needed for the
fixed-point crossing argument, but not for any individual step.
-/
@[expose] public section
namespace MISR.Walk.Marked.Auto

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
variable (T : Auto X) {r s : Bool} {a b c : X}

omit [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem map_fixed (r : Bool) (h : T.Fixed a) : T.map r a = a := by
  cases r
  · exact h
  · have e : T.map true (T.map false a) = a := T.inv false a
    rw [show T.map false a = a from h] at e
    exact e

omit [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem fixed_of_map (r : Bool) (h : T.map r a = a) : T.Fixed a := by
  have e := T.inv r a
  rw [h] at e
  cases r
  · exact h
  · exact e

omit [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem moves_opposite (r : Bool) (a : X) : T.Moves (!r) a ↔ T.map r a < a := by
  have e := T.mono (!r) (T.map r a) a
  rw [T.inv] at e
  exact e

omit [Std.IsLinearOrder X] in
theorem moves_unique (h : T.Moves r a) (g : T.Moves s a) : r = s := by
  by_cases e : r = s
  · exact e
  · have q : s = !r := by cases r <;> cases s <;> simp_all
    rw [q] at g
    exact False.elim ((Std.not_gt_of_lt h) ((T.moves_opposite r a).mp g))

omit [Std.IsLinearOrder X] in
theorem not_fixed_of_moves (h : T.Moves r a) : ¬ T.Fixed a :=
  fun fix => Std.ne_of_lt h (T.map_fixed r fix).symm

theorem moves_of_not_fixed (h : ¬ T.Fixed a) : ∃ r, T.Moves r a := by
  rcases Std.lt_trichotomy a (T.map false a) with l|e|g
  · exact ⟨false,l⟩
  · exact False.elim (h e.symm)
  · exact ⟨true,(T.moves_opposite false a).mpr g⟩

omit [Std.LawfulOrderLT X] in
theorem together_refl (ha : T.Moves r a) : T.Together r a a := by
  intro x hx
  have u := hx.elim id id
  rw [Std.le_antisymm u.2 u.1]
  exact ha

omit [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem together_symm (h : T.Together r a b) : T.Together r b a :=
  fun x hx => h x hx.symm

omit [Std.LawfulOrderLT X] in
theorem together_left (h : T.Together r a b) : T.Moves r a := by
  apply h
  rcases (Std.le_total : a ≤ b ∨ b ≤ a) with l|g
  · exact Or.inl ⟨Std.le_refl _,l⟩
  · exact Or.inr ⟨g,Std.le_refl _⟩

omit [Std.LawfulOrderLT X] in
theorem together_right (h : T.Together r a b) : T.Moves r b :=
  T.together_left (T.together_symm h)

omit [Std.LawfulOrderLT X] in
theorem together_trans (h : T.Together r a b) (k : T.Together r b c) :
    T.Together r a c := by
  intro x hx
  rcases hx with ⟨ax,xc⟩|⟨cx,xa⟩
  · rcases (Std.le_total : x ≤ b ∨ b ≤ x) with l|g
    · exact h x (.inl ⟨ax,l⟩)
    · exact k x (.inl ⟨g,xc⟩)
  · rcases (Std.le_total : x ≤ b ∨ b ≤ x) with l|g
    · exact k x (.inr ⟨cx,l⟩)
    · exact h x (.inr ⟨g,xa⟩)

theorem together_step (ha : T.Moves r a) : T.Together r a (T.map r a) := by
  intro x hx
  rcases hx with ⟨l,g⟩|⟨l,g⟩
  · rcases Std.le_iff_lt_or_eq.mp l with ax|e
    · exact Std.lt_of_le_of_lt g ((T.mono _ _ _).mpr ax)
    · subst x; exact ha
  · exact False.elim ((Std.not_le_of_gt ha) (Std.le_trans l g))

theorem together_between (ha : T.Moves r a) (ab : a ≤ b) (bf : b ≤ T.map r a) :
    T.Together r a b := by
  intro x hx
  apply T.together_step ha
  rcases hx with ⟨ax,xb⟩|⟨bx,xa⟩
  · exact .inl ⟨ax,Std.le_trans xb bf⟩
  · exact .inl ⟨Std.le_trans ab bx,Std.le_trans xa (Std.le_of_lt ha)⟩

omit [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
/-- At any step of the grid a fixed endpoint strictly to the right
remains strictly to the right. -/
theorem below_fixed (z : Nat → X) (step : ∀ i, T.map r (z i) = z (i+1))
    (fixed : T.Fixed b) (start : z 0 < b) (i : Nat) : z i < b := by
  induction i with
  | zero => exact start
  | succ i ih =>
    have e := (T.mono r _ _).mpr ih
    rwa [step,T.map_fixed r fixed] at e

omit [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem above_fixed (z : Nat → X) (step : ∀ i, T.map r (z i) = z (i+1))
    (fixed : T.Fixed a) (start : a < z 0) (i : Nat) : a < z i := by
  induction i with
  | zero => exact start
  | succ i ih =>
    have e := (T.mono r _ _).mpr ih
    rwa [step,T.map_fixed r fixed] at e

theorem together_iter (z : Nat → X) (step : ∀ i, T.map r (z i) = z (i+1))
    (start : T.Moves r (z 0)) (i : Nat) : T.Together r (z 0) (z i) := by
  induction i with
  | zero => exact T.together_refl start
  | succ i ih =>
    rw [← step]
    exact T.together_trans ih (T.together_step (T.together_right ih))

theorem together_cell (g : Opened.Grid X) (act : g.f = T.map r)
    (i : Nat) (hx : g.Own i a) : T.Together r (g.z 0) a := by
  have st (n : Nat) : T.map r (g.z n) = g.z (n+1) := act ▸ g.step n
  have mv (n : Nat) : T.Moves r (g.z n) := by
    unfold Moves
    rw [st]
    exact g.rise n
  apply T.together_trans (T.together_iter g.z st (mv 0) i)
  apply T.together_between (mv i) (Std.not_lt.mp hx.1)
  rw [st]
  exact Std.le_of_lt hx.2

/-! ## Crossing via the supremum of the subfixed points in [a,b] -/

theorem fixed_between (complete : Complete X) (ab : a ≤ b)
    (ha : a ≤ T.map r a) (hb : T.map r b ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ T.Fixed x := by
  let A : X → Prop := fun x => a ≤ x ∧ x ≤ b ∧ x ≤ T.map r x
  have left : A a := ⟨Std.le_refl _,ab,ha⟩
  have bound : ∀ x, A x → x ≤ b := fun _ h => h.2.1
  obtain ⟨c,up,least⟩ := complete A ⟨a,left⟩ ⟨b,bound⟩
  have ac := up a left
  have cb := least b bound
  have h : c ≤ T.map r c :=
    least _ (fun x hx => Std.le_trans hx.2.2 ((T.le r x c).mpr (up x hx)))
  have s : A (T.map r c) :=
    ⟨Std.le_trans ac h,Std.le_trans ((T.le r c b).mpr cb) hb,(T.le r _ _).mpr h⟩
  exact ⟨c,ac,cb,T.fixed_of_map r (Std.le_antisymm (up _ s) h)⟩

theorem together_iff (complete : Complete X) (ha : T.Moves r a) :
    T.Together r a b ↔
      ∀ x, ((a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) → ¬ T.Fixed x := by
  refine ⟨fun h x hx => T.not_fixed_of_moves (h x hx),?_⟩
  intro nf y hy
  apply Std.not_le.mp
  intro no
  rcases hy with ⟨ay,yb⟩|⟨by',ya⟩
  · obtain ⟨c,ac,cy,hc⟩ := T.fixed_between complete ay (Std.le_of_lt ha) no
    exact nf c (.inl ⟨ac,Std.le_trans cy yb⟩) hc
  · have yy : y ≤ T.map (!r) y := by
      have e := (T.le (!r) _ _).mpr no
      rwa [T.inv] at e
    have aa : T.map (!r) a ≤ a := by
      have e := (T.le (!r) _ _).mpr (Std.le_of_lt ha)
      rwa [T.inv] at e
    obtain ⟨c,yc,ca,hc⟩ := T.fixed_between complete ya yy aa
    exact nf c (.inr ⟨Std.le_trans by' yc,ca⟩) hc

end MISR.Walk.Marked.Auto
