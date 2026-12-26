module
public import Chain

/-!
# Old fragments in an opened path

Every join between neighboring cells is flagged. Hence no zero-hit
factor can straddle a join, including when the primitive word is empty.
-/

@[expose] public section
namespace MISR.Walk.Opened

variable {C : Type} {F : Classifier C} {d : Nat}

/-- A flagged step separates the two sides for the purpose of bounding gaps. -/
theorem gap_separator {a v : Word C} {e : C × C}
    (ha : a.length ≤ d) (he : F e = true) (hv : GapBound F d v) :
    GapBound F d (a ++ e :: v) := by
  intro x y z eq hy
  have absent : e ∉ y := by
    have filter : y.filter F = [] := List.length_eq_zero_iff.mp
      ((Phase.filter_hits F y).trans hy)
    exact fun h => List.filter_eq_nil_iff.mp filter e h he
  rcases List.append_eq_append_iff.mp eq.symm with ⟨b, hab, htail⟩ | ⟨b, _, htail⟩
  · rw [hab, List.length_append] at ha
    rcases List.append_eq_append_iff.mp htail with ⟨c, hbc, _⟩ | ⟨c, hyc, hrest⟩
    · rw [hbc, List.length_append] at ha
      omega
    · cases c with
      | nil => simpa [hyc] using (show b.length ≤ d by omega)
      | cons f c =>
        have hfe := (List.cons.inj hrest).1
        exact False.elim (absent (by simp [hyc, hfe]))
  · cases b with
    | nil =>
      cases y with
      | nil => exact Nat.zero_le _
      | cons f y =>
        have hfe := (List.cons.inj htail).1
        exact False.elim (absent (by simp [hfe]))
    | cons f b => exact hv b y z (List.cons.inj htail).2 hy

/-- Start at any elementary cell. No assumptions on flags inside a cell
are necessary for the gap estimate. -/
theorem chain_whole_gaps {part : Nat → Word C} {jump : Nat → C × C}
    {start n : Nat}
    (hp : ∀ i, start ≤ i → i ≤ start + n → (part i).length ≤ d)
    (hj : ∀ i, start ≤ i → i < start + n → F (jump i) = true) :
    GapBound F d (chain part jump start n) := by
  induction n generalizing start with
  | zero =>
    intro x y z eq _
    have h := hp start (Nat.le_refl _) (by omega)
    rw [chain] at eq
    rw [eq, List.length_append, List.length_append] at h
    omega
  | succ n ih =>
    rw [chain]
    exact gap_separator (hp _ (Nat.le_refl _) (by omega)) (hj _ (Nat.le_refl _) (by omega))
      (ih (fun i h h' => hp i (by omega) (by omega)) (fun i h h' => hj i (by omega) (by omega)))

/-- The bound holds for any clipped subpath, even when the cut removes
one or both end cells in part or in full. -/
theorem chain_gaps {C : Type} {F : Classifier C} {part : Nat → Word C}
    {jump : Nat → C × C} {n d : Nat} {w : Word C}
    (hp : ∀ i, i ≤ n → (part i).length = d)
    (hj : ∀ i, i < n → F (jump i) = true)
    (sub : ∃ x y, chain part jump 0 n = x ++ (w ++ y)) :
    GapBound F d w := by
  obtain ⟨a, b, eq⟩ := sub
  have whole : GapBound F d (chain part jump 0 n) :=
    chain_whole_gaps (fun i _ h => Nat.le_of_eq (hp i (by omega))) (fun i _ h => hj i (by omega))
  intro x y z hw hy
  exact whole (a ++ x) y (z ++ b) (by simp [eq, hw, List.append_assoc]) hy

end MISR.Walk.Opened
