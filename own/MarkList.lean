module
public import Components

/-!
# The extreme marks of a moving component

A list may be unsorted and have repetitions. Only the order among marks
of the chosen component matters. Fixed endpoints are automatically skipped.
-/
@[expose] public section
namespace MISR.Walk.Marked.Auto

variable {X : Type}

private theorem list_bound (R : X → X → Prop)
    (total : ∀ p q, R p q ∨ R q p)
    (trans : ∀ p q z, R p q → R q z → R p z)
    (P : X → Prop) (M : List X) (has : ∃ x, x ∈ M ∧ P x) :
    ∃ a, a ∈ M ∧ P a ∧ ∀ y, y ∈ M → P y → R a y := by
  induction M with
  | nil =>
    obtain ⟨_,hx,_⟩ := has
    contradiction
  | cons v M ih =>
    by_cases tail : ∃ x, x ∈ M ∧ P x
    · obtain ⟨a,ha,pa,low⟩ := ih tail
      by_cases advance : P v ∧ R v a
      · refine ⟨v,List.mem_cons_self,advance.1,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|h
        · exact (total _ _).elim id id
        · exact trans v a y advance.2 (low y h py)
      · refine ⟨a,List.mem_cons_of_mem _ ha,pa,?_⟩
        intro y hy py
        rcases List.mem_cons.mp hy with rfl|h
        · exact (total _ _).resolve_right (fun e => advance ⟨py,e⟩)
        · exact low y h py
    · have eq : ∀ z, z ∈ v :: M → P z → z = v :=
        fun z hz pz => (List.mem_cons.mp hz).resolve_right (fun h => tail ⟨z,h,pz⟩)
      obtain ⟨x,hx,px⟩ := has
      refine ⟨v,List.mem_cons_self,(eq x hx px) ▸ px,?_⟩
      intro y hy py
      rw [eq y hy py]
      exact (total _ _).elim id id

variable [LE X] [LT X] [Std.IsLinearOrder X] (T : Auto X)

/-- Take the first and last marks of the component containing x.
They can coincide if the component has only one distinct mark. -/
theorem extremes (M : List X) {r : Bool} {x : X} (hx : x ∈ M) (move : T.Moves r x) :
    ∃ a b, a ∈ M ∧ b ∈ M ∧ T.Together r a x ∧ T.Together r a b ∧
      (∀ y, y ∈ M → T.Together r a y → a ≤ y ∧ y ≤ b) := by
  have has : ∃ y, y ∈ M ∧ T.Together r x y := ⟨x,hx,T.together_refl move⟩
  obtain ⟨a,ma,xa,lo⟩ := list_bound (· ≤ ·) (fun _ _ => Std.le_total)
    (fun _ _ _ => Std.le_trans) _ M has
  obtain ⟨b,mb,xb,hi⟩ := list_bound (fun y z => z ≤ y) (fun _ _ => Std.le_total)
    (fun _ _ _ l h => Std.le_trans h l) _ M has
  have ax := T.together_symm xa
  refine ⟨a,b,ma,mb,ax,T.together_trans ax xb,?_⟩
  intro y my ay
  have xy := T.together_trans xa ay
  exact ⟨lo _ my xy,hi _ my xy⟩

end MISR.Walk.Marked.Auto
