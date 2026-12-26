module
public import MISR.Walk

/-!
# Old paths starting at a pending copy

A pending terminal t belongs to a path in every version. Its incident word
starts by switching to the opposite copy. We take as input the complete
incident path in each version and the fact that every available outward
word there is a prefix of that path. The latter fact uses unique row
ownership and the exclusion of pending terminals from old cyclic strips.

This module proves that maximizing over this finite list suffices for
Omission, and that a complete outward word ending at a globally free
copy is offered by exactly the maximizing versions. The empty word is
included. The final theorem assembles BlockData assuming a bound on the
old fragments, a common intervening word, and common phase avoidance.
-/

@[expose] public section
namespace MISR.Walk

variable {C : Type} {m : Nat} {A B : Offers C} {M : Matching C} {t : C}

/-- The incident path word at a single terminal for each version. -/
structure TerminalTrace (m : Nat) (A : Offers C) (M : Matching C) (t : C) where
  path : Nat → Word C
  offered : ∀ i, i < m → A i (path i)
  follows : ∀ i, i < m → Follows M t (path i)
  covers : ∀ i, i < m → ∀ w, A i w → Follows M t w → ∃ tail, path i = w ++ tail

namespace TerminalTrace

variable (T : TerminalTrace m A M t)

/-- A maximizing index, with the range condition stated separately. -/
def IsMax (j : Nat) : Prop :=
  ∀ i, i < m → (T.path i).length ≤ (T.path j).length

/-- Every offered outward word is bounded by the complete path of its version. -/
theorem outward_le {i : Nat} (hi : i < m) {v : Word C}
    (hv : A i v) (hf : Follows M t v) : v.length ≤ (T.path i).length := by
  obtain ⟨tail, eq⟩ := T.covers i hi v hv hf
  rw [eq, List.length_append]
  exact Nat.le_add_right _ _

/-- Find a maximizing version by comparing complete path lengths. -/
theorem exists_max (hm : 0 < m) : ∃ j, j < m ∧ T.IsMax j := by
  suffices ∀ n : Nat, 0 < n → ∃ j, j < n ∧
      ∀ i, i < n → (T.path i).length ≤ (T.path j).length from this m hm
  intro n
  induction n with
  | zero => exact fun h => False.elim (Nat.lt_irrefl 0 h)
  | succ n ih =>
    intro _
    by_cases hn : 0 < n
    · obtain ⟨j, hj, hmax⟩ := ih hn
      by_cases h : (T.path n).length ≤ (T.path j).length
      · refine ⟨j, by omega, ?_⟩
        intro i hi
        by_cases he : i = n
        · rw [he]
          exact h
        · exact hmax i (by omega)
      · refine ⟨n, Nat.lt_succ_self n, ?_⟩
        intro i hi
        by_cases he : i = n
        · simp [he]
        · exact Nat.le_trans (hmax i (by omega)) (Nat.le_of_lt (Nat.lt_of_not_ge h))
    · refine ⟨0, by omega, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      simp [hi0]

/-- The version must omit every occurrence, including an auxiliary one. -/
theorem omission {e : C × C} {j : Nat} (hj : j < m) (hmax : T.IsMax j)
    (drop : ∀ x y, ¬ B j (x ++ e :: y)) : Omission m A B M e t := by
  refine ⟨j, T.path j, hj, T.offered j hj, T.follows j hj, drop, ?_⟩
  intro i hi v hv hf
  exact Nat.le_trans (T.outward_le hi hv hf) (hmax i hi)

/-- No further step can follow the last switch of an old word with a free end. -/
theorem no_extension {u v : Word C} (free : M.mate (terminal M t u) = none)
    (walk : Follows M t (u ++ v)) : v = [] := by
  induction u generalizing t with
  | nil =>
    cases v with
    | nil => rfl
    | cons e v =>
      simp only [terminal] at free
      simp [Follows, free] at walk
  | cons e u ih =>
    simp only [terminal] at free
    simp only [List.cons_append, Follows] at walk
    exact ih free walk.2.2

/-- Even a different version cannot extend a path to a globally free terminal. -/
theorem stopped_eq {u v : Word C} (hu : Follows M t u) (hv : Follows M t v)
    (free : M.mate (terminal M t u) = none) (hlen : u.length ≤ v.length) :
    v = u := by
  obtain ⟨tail, rfl⟩ := common_prefix hu hv hlen
  rw [no_extension free hv, List.append_nil]

/-- A complete intervening word determines its exact old witness set.
The old word has at least one witness. No positive-length assumption is needed. -/
theorem offered_iff_max {base : Word C} (walk : Follows M t base)
    (free : M.mate (terminal M t base) = none)
    (seen : ∃ j, j < m ∧ A j base) {i : Nat} (hi : i < m) :
    A i base ↔ T.IsMax i := by
  constructor
  · intro hbase j hj
    have le := T.outward_le hi hbase walk
    by_cases h : base.length ≤ (T.path j).length
    · rw [stopped_eq walk (T.follows j hj) free h]
      exact le
    · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h)) le
  · intro hmax
    obtain ⟨j, hj, hjbase⟩ := seen
    have le := Nat.le_trans (T.outward_le hj hjbase walk) (hmax j hj)
    have h := T.offered i hi
    rwa [stopped_eq walk (T.follows i hi) free le] at h

/-- In particular, a free opposite slot forces every incident trace to be empty. -/
theorem empty_of_free (free : M.mate (M.opp t) = none) {i : Nat} (hi : i < m) :
    T.path i = [] := by
  apply stopped_eq (u := []) (by simp [Follows]) (T.follows i hi)
  · exact free
  · exact Nat.zero_le _

/-- Assemble the exact witness clauses of BlockData from the maximizing
indices. The gap and residue conditions are separate geometric inputs. -/
theorem blockData {F : Classifier C} {w base : Word C} {P : Versions m} {lo : Nat}
    (hp : 0 < P.size) (walk : Follows M t base)
    (free : M.mate (terminal M t base) = none)
    (seen : ∃ j, j < m ∧ A j base)
    (indices : ∀ i, i < m → (T.IsMax i ↔ ∃ k, k < P.size ∧ P.atIdx k = i))
    (gaps : GapBound F base.length w)
    (between : ∀ i, i < m → B i w → A i base)
    (avoid : ∀ k, k < P.size → B (P.atIdx k) w →
      ∀ b, lo ≤ b → b < lo + hits F w → b % P.size ≠ k) :
    BlockData m A B F w := by
  refine ⟨base, P, lo, hp, gaps, ?_, between, ?_, avoid⟩
  · intro k hk
    have hi := P.valid k hk
    exact (T.offered_iff_max walk free seen hi).mpr ((indices _ hi).mpr ⟨k, hk, rfl⟩)
  · intro i hi h
    exact (indices i hi).mp ((T.offered_iff_max walk free seen hi).mp h)

end TerminalTrace
end MISR.Walk
