module
public import Span

/-!
# Counting distinct cells of an interval refinement

Choose one representative of each nonempty cell in the order of the
pending map parameter. A terminal observation records the rank of its old
end interval. Its rank may increase or decrease, with the orientation
fixed for that observation. Distinct consecutive signatures suffice.
Neither lengths nor positive gaps between consecutive cells are needed.
-/
@[expose] public section
namespace MISR.Walk.Overlay

private theorem sum_mono {f g : Nat → Nat} (l : List Nat)
    (h : ∀ j ∈ l, f j ≤ g j) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h j (by simp)) (ih (fun k hk => h k (by simp [hk])))

private theorem sum_strict {f g : Nat → Nat} (l : List Nat)
    (h : ∀ j ∈ l, f j ≤ g j) (w : ∃ j ∈ l, f j ≠ g j) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at w
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons]
    have front := h j (by simp)
    have rest : ∀ k ∈ l, f k ≤ g k := fun k hk => h k (by simp [hk])
    obtain ⟨k,hk,diff⟩ := w
    rcases List.mem_cons.mp hk with eq|tail
    · subst k
      have := sum_mono l rest
      omega
    · have := ih rest ⟨k,tail,diff⟩
      omega

/-- A refinement with N+1 representatives has at most one plus the sum
of the individual rank budgets many cells. -/
theorem refinement_bound {N m : Nat} (f : Nat → Nat → Nat) (budget : Nat → Nat)
    (hbound : ∀ i, i ≤ N → ∀ j, j < m → f i j ≤ budget j)
    (mono : ∀ i, i < N → ∀ j, j < m → f i j ≤ f (i+1) j)
    (change : ∀ i, i < N → ∃ j, j < m ∧ f i j ≠ f (i+1) j) :
    N ≤ ((List.range m).map budget).sum := by
  have progress : ∀ i, i ≤ N → i ≤ ((List.range m).map (f i)).sum := by
    intro i
    induction i with
    | zero => intros; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      obtain ⟨j,hj,diff⟩ := change i hi
      have strict : ((List.range m).map (f i)).sum < ((List.range m).map (f (i+1))).sum :=
        sum_strict _ (fun k hk => mono i hi k (List.mem_range.mp hk))
          ⟨j,List.mem_range.mpr hj,diff⟩
      exact Nat.le_trans (Nat.succ_le_succ (ih (by omega))) strict
  exact Nat.le_trans (progress N (Nat.le_refl _))
    (sum_mono _ (fun j hj => hbound N (Nat.le_refl _) j (List.mem_range.mp hj)))

/-- Reverse each decreasing rank by complementing in its own budget.
The orientation is chosen once for each observation. -/
theorem oriented_refinement_bound {N m : Nat} (f : Nat → Nat → Nat) (budget : Nat → Nat)
    (hbound : ∀ i, i ≤ N → ∀ j, j < m → f i j ≤ budget j)
    (direction : ∀ j, j < m →
      (∀ i, i < N → f i j ≤ f (i+1) j) ∨ (∀ i, i < N → f (i+1) j ≤ f i j))
    (change : ∀ i, i < N → ∃ j, j < m ∧ f i j ≠ f (i+1) j) :
    N ≤ ((List.range m).map budget).sum := by
  classical
  let rising := fun j => ∀ i, i < N → f i j ≤ f (i+1) j
  let g := fun i j => if rising j then f i j else budget j - f i j
  apply refinement_bound (m:=m) g budget
  · intro i hi j hj
    unfold g
    split
    · exact hbound i hi j hj
    · exact Nat.sub_le _ _
  · intro i hi j hj
    unfold g
    by_cases h : rising j
    · rw [ite_eq_left h,ite_eq_left h]
      exact h i hi
    · rw [ite_eq_right h,ite_eq_right h]
      exact Nat.sub_le_sub_left ((direction j hj).resolve_left h i hi) _
  · intro i hi
    obtain ⟨j,hj,ne⟩ := change i hi
    refine ⟨j,hj,?_⟩
    have prev := hbound i (by omega) j hj
    have next := hbound (i+1) hi j hj
    unfold g
    split <;> omega

end MISR.Walk.Overlay
