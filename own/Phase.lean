module
public import MISR.Walk
/-! Physical boundary indices in the origin round. -/
@[expose] public section
namespace MISR.Walk.Phase
variable {α β C : Type} {m : Nat}

theorem owned_step [LE α] [LT α] (f : α → α)
    (le : ∀ a b, f a ≤ f b ↔ a ≤ b) (lt : ∀ a b, f a < f b ↔ a < b)
    (a b x : α) : (f a ≤ f x ∧ f x < f b) ↔ (a ≤ x ∧ x < b) :=
  and_congr (le _ _) (lt _ _)

/-- Reversing a display coordinate reverses endpoint inclusion. -/
theorem owned_reversed [LE α] [LT α] [LE β] [LT β] (g : α → β)
    (le : ∀ a b, g b ≤ g a ↔ a ≤ b) (lt : ∀ a b, g b < g a ↔ a < b)
    (a b x : α) : (g b < g x ∧ g x ≤ g a) ↔ (a ≤ x ∧ x < b) := by
  rw [lt, le, and_comm]

theorem restrict_ownership (E : Nat → α → Prop)
    (unique : ∀ i j x, E i x → E j x → i = j)
    (V : α → Prop) (i j : Nat) (x : α) (owner : E i x)
    (clipped : E j x ∧ V x) : i = j :=
  unique i j x owner clipped.1

/-- One cell per step, without immediate reversal. -/
structure Steps (s : Nat) (c : Nat → Nat) : Prop where
  one : ∀ i, i < s → c (i+1) = c i + 1 ∨ c i = c (i+1) + 1
  forward : ∀ i, i+1 < s → c (i+1+1) ≠ c i

theorem Steps.direction {s : Nat} {c : Nat → Nat} (h : Steps s c) :
    (∀ i, i ≤ s → c i = c 0 + i) ∨ (∀ i, i ≤ s → c i + i = c 0) := by
  by_cases h0 : s = 0
  · left
    intro i hi
    have hi' : i = 0 := by omega
    simp [hi']
  rcases h.one 0 (by omega) with hi | hi
  · left
    have step : ∀ i, i < s → c (i+1) = c i + 1 := by
      intro i
      induction i with
      | zero => exact fun _ => hi
      | succ i ih =>
        intro hlt
        have h1 := ih (by omega)
        have h2 := h.one (i+1) hlt
        have h3 := h.forward i hlt
        omega
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := step i hlt
      omega
  · right
    have step : ∀ i, i < s → c i = c (i+1) + 1 := by
      intro i
      induction i with
      | zero => exact fun _ => hi
      | succ i ih =>
        intro hlt
        have h1 := ih (by omega)
        have h2 := h.one (i+1) hlt
        have h3 := h.forward i hlt
        omega
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := step i hlt
      omega

def low (s : Nat) (c : Nat → Nat) := min (c 0) (c s) + 1

/-- Exact run of physical boundary labels in either direction. -/
theorem Steps.cover {s : Nat} {c : Nat → Nat} (h : Steps s c) (b : Nat) :
    (low s c ≤ b ∧ b < low s c + s) ↔
    ∃ i, i < s ∧ max (c i) (c (i+1)) = b := by
  unfold low
  rcases h.direction with up | down
  · have hs := up s (by omega)
    constructor
    · rintro ⟨hl,hr⟩
      let i := b - c 0 - 1
      have hi : i < s := by unfold i; omega
      refine ⟨i,hi,?_⟩
      have h1 := up i (by omega)
      have h2 := up (i+1) (by omega)
      have h3 : i = b - c 0 - 1 := rfl
      omega
    · rintro ⟨i,hi,hb⟩
      have h1 := up i (by omega)
      have h2 := up (i+1) (by omega)
      omega
  · have hs := down s (by omega)
    constructor
    · rintro ⟨hl,hr⟩
      let i := c 0 - b
      have hi : i < s := by unfold i; omega
      refine ⟨i,hi,?_⟩
      have h1 := down i (by omega)
      have h2 := down (i+1) (by omega)
      have h3 : i = c 0 - b := rfl
      omega
    · rintro ⟨i,hi,hb⟩
      have h1 := down i (by omega)
      have h2 := down (i+1) (by omega)
      omega

theorem filter_hits (F : Classifier C) (w : Word C) :
    (w.filter F).length = hits F w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    cases h : F e <;> simp [hits,h,ih,Nat.add_comm]

structure BoundaryTrace (F : Classifier C) (w : Word C)
    (label : C × C → Nat) (c : Nat → Nat) : Prop where
  moves : Steps (hits F w) c
  read : ∀ i, (hi : i < (w.filter F).length) →
    label ((w.filter F)[i]) = max (c i) (c (i+1))

/-- Local permission at each used edge suffices for the full interval
quantifier of BlockData. The label function is on physical pairs. -/
theorem BoundaryTrace.avoid {B : Offers C} {P : Versions m} {w : Word C}
    {F : Classifier C} {label : C × C → Nat} {c : Nat → Nat}
    (h : BoundaryTrace F w label c)
    (permits : ∀ k, k < P.size → B (P.atIdx k) w →
       ∀ e ∈ w, F e = true → label e % P.size ≠ k) :
    ∀ k, k < P.size → B (P.atIdx k) w →
      ∀ b, low (hits F w) c ≤ b → b < low (hits F w) c + hits F w →
        b % P.size ≠ k := by
  intro k hk hw b hl hr
  obtain ⟨i,hi,hi'⟩ := (h.moves.cover b).mp ⟨hl,hr⟩
  have hf : i < (w.filter F).length := by rw [filter_hits]; exact hi
  have hel := List.mem_filter.mp (List.getElem_mem hf)
  have notCut := permits k hk hw _ hel.1 hel.2
  rw [h.read i hf,hi'] at notCut
  exact notCut

theorem old_factor {A B : Offers C} {w u : Word C} {F : Classifier C}
    (factors : ∀ j, j < m → ∀ x y z, B j (x ++ (y ++ z)) → B j y)
    (unchanged : ∀ j, j < m → ∀ y, B j y → hits F y = 0 → A j y)
    (inside : ∃ x y, w = x ++ (u ++ y)) (zero : hits F u = 0) :
    ∀ j, j < m → B j w → A j u := by
  obtain ⟨x,y,rfl⟩ := inside
  intro j hj hw
  exact unchanged j hj u (factors j hj x u y hw) zero

end MISR.Walk.Phase
