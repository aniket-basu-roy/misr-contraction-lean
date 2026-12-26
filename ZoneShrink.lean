module
public import ZoneCount
@[expose] public section

/-! Compress an arbitrary finite ordered partition. No two points with
the same original label are ever separated. Nonempty new pieces are
either original fibres or too short for two successive returns. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs

def foldAt (j x : ℕ) : ℕ := if x ≤ j then x else x-1

theorem fold_safe {U : Set ℝ} {Q : ℝ → ℕ} {Safe : Set ℝ → Prop} {j : ℕ}
    (orig : ∀ i : ℕ, Safe {t ∈ U | Q t = i})
    (pair : Safe {t ∈ U | j ≤ Q t ∧ Q t ≤ j+1}) :
    ∀ i : ℕ, Safe {t ∈ U | foldAt j (Q t) = i} := by
  intro i
  suffices Safe {t ∈ U | foldAt j (Q t) = i} from this
  have split (t : ℝ) : foldAt j (Q t) = i ↔
      if i < j then Q t = i else if i = j then j ≤ Q t ∧ Q t ≤ j+1 else Q t = i+1 := by
    unfold foldAt
    split_ifs <;> omega
  simp only [split]
  by_cases lt : i < j
  · simp only [if_pos lt]
    exact orig _
  by_cases eq : i = j
  · simp only [if_neg lt,if_pos eq]
    exact pair
  · simp only [if_neg lt,if_neg eq]
    exact orig _

theorem shrink {s N : ℕ} {p : Slice s} (mv : Moving p) (reg : Regular p.1)
    (P : ℝ → ℕ) (Safe : Set ℝ → Prop)
    (short : ∀ V ⊆ p.2, (¬ ∃ x ∈ V, p.1.h (p.1.h x) ∈ V) → Safe V)
    (mono : MonotoneOn P p.2) (bound : ∀ t ∈ p.2, P t < N)
    (good : ∀ j : ℕ, Safe {t ∈ p.2 | P t=j}) :
    ∃ Q : ℝ → ℕ, MonotoneOn Q p.2 ∧ (∀ t ∈ p.2, Q t < s) ∧
      (∀ x ∈ p.2, ∀ y ∈ p.2, P x=P y → Q x=Q y) ∧ ∀ j : ℕ, Safe {t ∈ p.2 | Q t=j} := by
  classical
  let Admits (n : ℕ) := ∃ Q : ℝ → ℕ, MonotoneOn Q p.2 ∧ (∀ t ∈ p.2, Q t < n) ∧
    (∀ x ∈ p.2, ∀ y ∈ p.2, P x=P y → Q x=Q y) ∧ ∀ j : ℕ, Safe {t ∈ p.2 | Q t=j}
  have existsN : ∃ n, Admits n := ⟨N,P,mono,bound,fun _ _ _ _ h => h,good⟩
  let n := Nat.find existsN
  obtain ⟨Q,inc,range,coarser,ok⟩ := (show Admits n from Nat.find_spec existsN)
  have forced (j : ℕ) (hj : j+1 < n) :
      ∃ x ∈ {t ∈ p.2 | j ≤ Q t ∧ Q t ≤ j+1},
        p.1.h (p.1.h x) ∈ {t ∈ p.2 | j ≤ Q t ∧ Q t ≤ j+1} := by
    by_contra no
    have both := short _ (fun _ ht => ht.1) no
    have less : n ≤ n-1 := by
      apply Nat.find_min' existsN
      refine ⟨fun x => foldAt j (Q x),?_,?_,?_,fold_safe ok both⟩
      · intro x hx y hy le
        have h := inc hx hy le
        dsimp [foldAt]
        split_ifs <;> omega
      · intro x hx
        have h := range x hx
        dsimp [foldAt]
        split <;> omega
      · exact fun x hx y hy eq => congrArg (foldAt j) (coarser _ hx _ hy eq)
    omega
  have disjointPairs (i : ℕ) (hi : i < n/2) := forced (2*i) (by omega)
  choose! z hz hz' using disjointPairs
  have live (j : ℕ) (hj : j < n/2) : z j ∈ p.2 ∧ p.1.h (p.1.h (z j)) ∈ p.2 :=
    ⟨(hz j hj).1,(hz' j hj).1⟩
  have sep (i j : ℕ) (hi : i < n/2) (hj : j < n/2) (lt : i < j) :
      max (z i) (p.1.h (p.1.h (z i))) < min (z j) (p.1.h (p.1.h (z j))) := by
    have ordered {a b : ℝ} (ha : a ∈ {t ∈ p.2 | 2*i ≤ Q t ∧ Q t ≤ 2*i+1})
        (hb : b ∈ {t ∈ p.2 | 2*j ≤ Q t ∧ Q t ≤ 2*j+1}) : a < b := by
      apply lt_of_not_ge
      intro le
      exact (show Q a < Q b from ha.2.2.trans_lt
        ((show 2*i+1 < 2*j by omega).trans_le hb.2.1)).not_ge (inc hb.1 ha.1 le)
    exact max_lt (lt_min (ordered (hz i hi) (hz j hj)) (ordered (hz i hi) (hz' j hj)))
      (lt_min (ordered (hz' i hi) (hz j hj)) (ordered (hz' i hi) (hz' j hj)))
  have cap := mv.triples reg z live sep
  exact ⟨Q,inc,fun x hx => (range x hx).trans_le (by omega),coarser,ok⟩
end MISR.Integration.Destination.Native
