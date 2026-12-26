module
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Lax610153Proofs.DomainUnion in Sándor Kisfaludi-Bak's
RectangleIndependentSet, commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f
(formalizers GPT-6.3 Astra and GPT-6.2 Sol). The stronger price also
records existence of targets on one common arrival copy.
-/
public import Lax610153Proofs.DomainUnion
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.BandMaps Lax610153.Bands Lax610153.Orientation Lax610153.TimeRanges

def arrivalCost (P : Lax610153.Walks.System) (z : ℕ) :=
  ∃ F : Set (Set Tick), F.Finite ∧ F.ncard ≤ z ∧ (∀ I ∈ F, Band I) ∧ ⋃₀ F = dom P ∧
    ∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, ∃ u v, P x u ∧ P y v ∧ sameCopy u v

theorem arrivalCost.domainCost {P : Lax610153.Walks.System} {z : ℕ} (h : arrivalCost P z) :
    domainCost P z := by
  obtain ⟨F,h,c,b,e,_⟩ := h
  exact ⟨F,h,c,b,e⟩

theorem arrivalCost.mono {P : Lax610153.Walks.System} {z z' : ℕ} (h : arrivalCost P z)
    (le : z ≤ z') : arrivalCost P z' := by
  obtain ⟨F,h,c,b,e,a⟩ := h
  exact ⟨F,h,c.trans le,b,e,a⟩

/-- The union of two relations is covered by the bands covering their domains. -/
theorem arrival_or {P Q : Lax610153.Walks.System} {a b : ℕ}
    (cp : arrivalCost P a) (cq : arrivalCost Q b) :
    arrivalCost (fun x y => P x y ∨ Q x y) (a + b) := by
  obtain ⟨F, finiteF, sizeF, bandF, coverF,arrF⟩ := cp
  obtain ⟨G, finiteG, sizeG, bandG, coverG,arrG⟩ := cq
  refine ⟨F ∪ G, finiteF.union finiteG,
    (Set.ncard_union_le F G).trans (Nat.add_le_add sizeF sizeG),
    fun I hI => hI.elim (bandF I) (bandG I), ?_, ?_⟩
  · rw [Set.sUnion_union, coverF, coverG]
    ext x
    change (∃ y, P x y) ∨ (∃ y, Q x y) ↔ ∃ y, P x y ∨ Q x y
    exact exists_or.symm
  · rintro I (h | h) x hx y hy
    · obtain ⟨u,v,a,b,s⟩ := arrF _ h _ hx _ hy
      exact ⟨u,v,.inl a,.inl b,s⟩
    · obtain ⟨u,v,a,b,s⟩ := arrG _ h _ hx _ hy
      exact ⟨u,v,.inr a,.inr b,s⟩

/-- A finite union is covered by the bands of its component domains. -/
theorem arrival_union {ι : Type} {S : Set ι} (fin : S.Finite)
    (Q : ι → Lax610153.Walks.System) (b : ι → ℕ)
    (price : ∀ i ∈ S, arrivalCost (Q i) (b i)) :
    arrivalCost (fun x y => ∃ i ∈ S, Q i x y) (∑ i ∈ fin.toFinset, b i) := by
  classical
  have finiteUnion (t : Finset ι) (ht : ∀ i ∈ t, arrivalCost (Q i) (b i)) :
      arrivalCost (fun x y => ∃ i ∈ t, Q i x y) (∑ i ∈ t, b i) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨∅, Set.finite_empty, by simp, by simp, ?_, by simp⟩
      ext x
      simp [dom]
    | @insert i t fresh ih =>
      rw [Finset.sum_insert fresh]
      have unionEq : (fun x y => ∃ j ∈ insert i t, Q j x y) =
          (fun x y => Q i x y ∨ ∃ j ∈ t, Q j x y) := by
        funext x y
        apply propext
        constructor
        · rintro ⟨j, hj, edge⟩
          rcases Finset.mem_insert.mp hj with rfl | rest
          · exact Or.inl edge
          · exact Or.inr ⟨j, rest, edge⟩
        · rintro (edge | ⟨j, hj, edge⟩)
          · exact ⟨i, Finset.mem_insert_self i t, edge⟩
          · exact ⟨j, Finset.mem_insert_of_mem hj, edge⟩
      rw [unionEq]
      exact arrival_or (ht i (Finset.mem_insert_self i t))
        (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)))
  simpa only [Set.Finite.mem_toFinset] using
    finiteUnion fin.toFinset (fun i hi => price i (fin.mem_toFinset.mp hi))

/-- A common bound for each component yields a linear bound in the index count. -/
theorem arrival_union_le {ι : Type} {S : Set ι} (fin : S.Finite)
    (Q : ι → Lax610153.Walks.System) {b : ℕ}
    (price : ∀ i ∈ S, arrivalCost (Q i) b) :
    arrivalCost (fun x y => ∃ i ∈ S, Q i x y) (S.ncard * b) := by
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Set.ncard_eq_toFinset_card S fin] using
    arrival_union fin Q (fun _ => b) price

end MISR.Integration.Destination.Native.Render
