module
public import LineCore

/-!
# Stopping a right-moving orbit

The bounded-orbit supremum is fixed, using only an order isomorphism
and completeness. Stopping is strict, so a marked orbit point at the
right extreme still starts its own cell. The direction parameter treats
a left-moving return by applying the inverse throughout.
-/
@[expose] public section
namespace MISR.Walk.Marked.Auto
open Opened

variable {X : Type} [LT X] [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
variable (T : Auto X) (r : Bool) (a b : X) (h : T.Moves r a)

def grid : Grid X :=
  Grid.fromMark (T.map r) a (fun p q => Std.lt_trans p q) (fun _ => Std.lt_irrefl)
    (T.mono r) h

theorem start_grid : (T.grid r a h).z 0 = a := rfl

theorem step_grid (i : Nat) :
    T.map r ((T.grid r a h).z i) = (T.grid r a h).z (i+1) :=
  (T.grid r a h).step i

/-- A fixed barrier cannot be crossed or reached in finitely many steps. -/
theorem barrier (fixed : T.Fixed b) (ab : a < b) (i : Nat) :
    (T.grid r a h).z i < b := by
  have e : T.map r b = b := by
    cases r
    · exact fixed
    · have u := T.inv false b
      rw [show T.map false b = b from fixed] at u
      exact u
  induction i with
  | zero => exact ab
  | succ i ih =>
    have smaller := (T.mono r _ _).mpr ih
    rw [T.step_grid r a h i,e] at smaller
    exact smaller

/-- The supremum of a bounded forward orbit is fixed. The inverse image
of the supremum bounds every iterate since the next iterate is bounded. -/
theorem bounded_fixed (c : Complete X) (bound : ∀ i, (T.grid r a h).z i ≤ b) :
    ∃ s, a ≤ s ∧ s ≤ b ∧ T.map r s = s := by
  let G := T.grid r a h
  let A : X → Prop := fun x => ∃ i, G.z i = x
  have hb : ∀ x, A x → x ≤ b := by rintro _ ⟨i,rfl⟩; exact bound i
  obtain ⟨s,upper,least⟩ := c A ⟨_,0,rfl⟩ ⟨b,hb⟩
  have top (i : Nat) : G.z i ≤ s := upper _ ⟨i,rfl⟩
  refine ⟨s,top 0,least b hb,Std.le_antisymm ?_ ?_⟩
  · have l : s ≤ T.map (!r) s := by
      apply least
      rintro _ ⟨i,rfl⟩
      have e := (T.le (!r) _ s).mpr (top (i+1))
      change T.map (!r) (T.map r (G.z i)) ≤ _ at e
      rwa [T.inv] at e
    have le := (T.le r _ _).mpr l
    have e := T.inv (!r) s
    rw [Bool.not_not] at e
    rwa [e] at le
  · apply least
    rintro _ ⟨i,rfl⟩
    exact Std.le_trans (Std.le_of_lt (G.rise i)) ((T.le r _ _).mpr (top i))

theorem escapes (c : Complete X) (hab : T.Together r a b) :
    ∃ n, b < (T.grid r a h).z n := by
  apply Classical.byContradiction
  intro bad
  have bound : ∀ i, (T.grid r a h).z i ≤ b :=
    fun i => Std.not_lt.mp (fun lt => bad ⟨i,lt⟩)
  obtain ⟨s,lo,hi,e⟩ := T.bounded_fixed r a b h c bound
  have step : s < T.map r s := hab s (Or.inl ⟨lo,hi⟩)
  rw [e] at step
  exact Std.lt_irrefl step

theorem firstIndex (p : Nat → Prop) (ex : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i, i < n → ¬ p i := by
  obtain ⟨n,hn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ i, i < n ∧ p i
    · obtain ⟨i,lt,hi⟩ := smaller
      exact ih i lt hi
    · exact ⟨n,hn,fun i lt hi => smaller ⟨i,lt,hi⟩⟩

variable (c : Complete X) (hab : T.Together r a b)

/-- The number of elementary intervals, ending strictly beyond b. -/
noncomputable def stop : Nat :=
  Classical.choose (firstIndex _ (T.escapes r a b h c hab))

theorem past : b < (T.grid r a h).z (T.stop r a b h c hab) :=
  (Classical.choose_spec (firstIndex _ (T.escapes r a b h c hab))).1

theorem before {i : Nat} (hi : i < T.stop r a b h c hab) : (T.grid r a h).z i ≤ b :=
  Std.not_lt.mp ((Classical.choose_spec (firstIndex _ (T.escapes r a b h c hab))).2 i hi)

theorem stop_pos (ab : a ≤ b) : 0 < T.stop r a b h c hab := by
  have lt := T.past r a b h c hab
  by_cases z : T.stop r a b h c hab = 0
  · rw [z,T.start_grid r a h] at lt
    exact False.elim (Std.not_lt_of_ge ab lt)
  · omega

theorem cover {x : X} (ax : a ≤ x) (xb : x ≤ b) :
    ∃ i, i < T.stop r a b h c hab ∧ (T.grid r a h).Own i x := by
  have last := Std.lt_of_le_of_lt xb (T.past r a b h c hab)
  obtain ⟨n,hn,hmin⟩ := firstIndex (fun i => x < (T.grid r a h).z i) ⟨_,last⟩
  have le : n ≤ T.stop r a b h c hab :=
    Nat.le_of_not_gt (fun lt => hmin _ lt last)
  cases n with
  | zero => exact False.elim (Std.not_lt_of_ge ax hn)
  | succ i => exact ⟨i,le,hmin i (Nat.lt_succ_self i),hn⟩

theorem unique_cover {x : X} (ax : a ≤ x) (xb : x ≤ b) :
    ∃ i, i < T.stop r a b h c hab ∧ (T.grid r a h).Own i x ∧
      ∀ k, (T.grid r a h).Own k x → k = i := by
  obtain ⟨i,hi,hx⟩ := T.cover r a b h c hab ax xb
  exact ⟨i,hi,hx,fun _ hk => (T.grid r a h).owner_unique hk hx⟩

theorem rightmost (ab : a ≤ b) :
    (T.grid r a h).Own (T.stop r a b h c hab - 1) b := by
  have pos := T.stop_pos r a b h c hab ab
  refine ⟨Std.not_lt.mpr (T.before r a b h c hab (by omega)),?_⟩
  rw [Nat.sub_add_cancel pos]
  exact T.past r a b h c hab

/-- Includes the one-mark case i = 0. -/
theorem landing (ab : a ≤ b) {i : Nat} (e : (T.grid r a h).z i = b) :
    T.stop r a b h c hab = i+1 := by
  have pos := T.stop_pos r a b h c hab ab
  have owns := (T.grid r a h).endpoint i
  rw [e] at owns
  have equal := (T.grid r a h).owner_unique owns (T.rightmost r a b h c hab ab)
  omega

end MISR.Walk.Marked.Auto
