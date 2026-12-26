module
public import StaggerBoundary

/-! # The range of an allowed run, including a prescribed orbit endpoint -/
@[expose] public section
namespace MISR.Walk.Opened

theorem zone_iff {p k a b : Nat} (ab : a ≤ b) :
    zone p k a = zone p k b ↔ ∀ j, a < j → j ≤ b → j % p ≠ k := by
  refine ⟨no_internal_cut,?_⟩
  intro none
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases same : a = b+1
    · rw [same]
    rw [zone,ite_eq_right (none _ (by omega) (by omega)),Nat.add_zero]
    exact ih (by omega) fun j hj l => none j hj (by omega)

/-- No possible run can contain more cells than there are residues. -/
theorem zone_width {p k a b : Nat} (hk : k < p) (ab : a ≤ b)
    (same : zone p k a = zone p k b) : b - a + 1 ≤ p := by
  have hp : 0 < p := by omega
  have sm := Nat.mod_lt a hp
  by_cases inc : a % p < k
  · apply Classical.byContradiction
    intro bad
    have hit := no_internal_cut same (a + (k - a%p)) (by omega) (by omega)
    apply hit
    rw [← Nat.mod_add_mod,show a % p + (k - a%p) = k by omega,Nat.mod_eq_of_lt hk]
  · apply Classical.byContradiction
    intro bad
    have hit := no_internal_cut same (a + (k+p - a%p)) (by omega) (by omega)
    apply hit
    rw [← Nat.mod_add_mod,show a % p + (k+p - a%p) = k+p by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt hk]

namespace Run
variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : System X C K m A M F} (Q : Run S)

theorem phase_width {i : Nat} (h : Q.permits i) :
    Q.n + 1 ≤ (S.family Q.b).size ∧ (S.family Q.b).size ≤ m := by
  obtain ⟨k,hk,_,_,z⟩ := h
  exact ⟨zone_width hk Q.order z,(S.family Q.b).size_le⟩

/-- Longer alternative embeddings confer no additional permissions.
Uses the first *complete* primitive between occurrences in this very run. -/
theorem offers_full (multi : 2 ≤ Q.n) (i : Nat) :
    S.offers i Q.path ↔ Q.permits i := by
  have sub : Q.contains Q.path := ⟨[],[],by simp⟩
  refine ⟨?_,fun p => ⟨Q,p,sub⟩⟩
  intro off
  have two : 2 ≤ hits F Q.path := by rw [Q.count_path]; exact multi
  obtain ⟨d,lim,_,_,_,_,_,cut⟩ := Q.fixed S.covers_self sub two
  rw [Q.count_path] at lim cut
  have zero : d = 0 := by omega
  subst d
  have first : min (Q.cell 0) (Q.cell (0+Q.n)) + 1 = Q.lo+1 := by
    have := Q.order
    unfold cell n
    cases Q.rev <;> simp <;> omega
  rw [first] at cut
  obtain ⟨T,p,st⟩ := off
  rw [permits,← Q.same_block T sub st two] at p
  obtain ⟨k,hk,rfl,ne,z⟩ := p
  refine ⟨k,hk,rfl,ne,(zone_iff Q.order).mpr ?_⟩
  intro b l r
  have off' : S.offers ((S.family Q.b).atIdx k) Q.path :=
    ⟨T,by rw [permits,← Q.same_block T sub st two]; exact ⟨k,hk,rfl,ne,z⟩,st⟩
  exact cut _ hk off' b l (by unfold n; omega)

end Run
end MISR.Walk.Opened
