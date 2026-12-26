module
public import RoundAudit

/-!
# Recovering the old terminal traces

Determinism and a single traversal to a free terminal bound the lengths
of all outward words. Each version has an attained maximum even when
the set of physical copies is infinite. The empty word handles a
one-row primitive path without identifying it with any one vertex.
-/

@[expose] public section
namespace MISR.Walk.Opened

/-- A nonempty family of words with bounded lengths has a longest member.
Only the length bound needs to be finite. -/
theorem word_maximum {C : Type} (R : Word C → Prop) (empty : R [])
    (n : Nat) (bounded : ∀ v, R v → v.length ≤ n) :
    ∃ p, R p ∧ ∀ v, R v → v.length ≤ p.length := by
  induction n with
  | zero => exact ⟨[], empty, bounded⟩
  | succ n ih =>
    by_cases top : ∃ p, R p ∧ p.length = n+1
    · obtain ⟨p, hp, eq⟩ := top
      exact ⟨p, hp, fun v hv => eq.symm ▸ bounded v hv⟩
    · apply ih
      intro v hv
      have h := bounded v hv
      have ne : v.length ≠ n+1 := fun he => top ⟨v, hv, he⟩
      omega

/-- Choose one longest old offer at a pending copy in each version.
All shorter outward words there are prefixes by the common matching. -/
theorem trace_of_free {C : Type} {m : Nat} {A : Offers C} {M : Matching C}
    {t : C} {u : Word C} (empty : ∀ i, i < m → A i [])
    (walk : Follows M t u) (free : M.mate (terminal M t u) = none) :
    Nonempty (TerminalTrace m A M t) := by
  let R (i : Nat) (v : Word C) := A i v ∧ Follows M t v
  have choice : ∀ i, ∃ p, i < m → R i p ∧ ∀ v, R i v → v.length ≤ p.length := by
    intro i
    by_cases hi : i < m
    · have bound : ∀ v, R i v → v.length ≤ u.length := by
        intro v hv
        by_cases h : u.length ≤ v.length
        · simp [TerminalTrace.stopped_eq walk hv.2 free h]
        · omega
      obtain ⟨p, hp⟩ := word_maximum (R i) ⟨empty i hi, by simp [Follows]⟩ u.length bound
      exact ⟨p, fun _ => hp⟩
    · exact ⟨[], fun hi' => False.elim (hi hi')⟩
  let path := fun i => Classical.choose (choice i)
  have spec : ∀ i, i < m → R i (path i) ∧ ∀ v, R i v → v.length ≤ (path i).length :=
    fun i => Classical.choose_spec (choice i)
  exact ⟨{
    path := path
    offered := fun i hi => (spec i hi).1.1
    follows := fun i hi => (spec i hi).1.2
    covers := fun i hi v hv hf =>
      common_prefix hf (spec i hi).1.2 ((spec i hi).2 v ⟨hv, hf⟩)
  }⟩

/-- Full primitive traversals inside the family and strict truncation
outside it identify the maximizing indices at the same old terminal. -/
theorem slot_trace {C : Type} {m : Nat} {A : Offers C} {M : Matching C}
    {t : C} {u : Word C} {P : Versions m}
    (empty : ∀ i, i < m → A i [])
    (walk : Follows M t u) (free : M.mate (terminal M t u) = none)
    (pos : 0 < P.size) (full : ∀ k, k < P.size → A (P.atIdx k) u)
    (short : ∀ i, i < m → P.outside i → ∀ v, A i v → Follows M t v → v.length < u.length) :
    ∃ T : TerminalTrace m A M t,
      ∀ i, i < m → (T.IsMax i ↔ ∃ k, k < P.size ∧ P.atIdx k = i) := by
  obtain ⟨T⟩ := trace_of_free empty walk free
  have seen : ∃ j, j < m ∧ A j u := ⟨_, P.valid 0 pos, full 0 pos⟩
  refine ⟨T, ?_⟩
  intro i hi
  rw [← T.offered_iff_max walk free seen hi]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have out : P.outside i := fun k hk he => hn ⟨k, hk, he⟩
    exact Nat.lt_irrefl _ (short i hi out u h walk)
  · rintro ⟨k, hk, rfl⟩
    exact full k hk

end MISR.Walk.Opened
