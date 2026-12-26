module
public import Terminal
public import Phase
public import Transport

/-!
# From the finite trace conditions to Lean's LocalRound
These results use the original Walk module without changing its definitions.
The geometric facts that produce the trace data are proved on paper.
-/

@[expose] public section
namespace MISR.Walk
open Phase
variable {C : Type} {m : Nat} {A B : Offers C} {M : Matching C}
    {F : Classifier C} {w : Word C}

/-- Geometric data from one witness, plus local tests of the physical
boundary labels against each version's allowed phase interval. The integer
interval of all crossed boundaries is not supplied. -/
structure PhaseEvidence (m : Nat) (A B : Offers C) (M : Matching C)
    (F : Classifier C) (w : Word C) where
  t : C
  tr : TerminalTrace m A M t
  u : Word C
  factor : ∃ x y, w = x ++ (u ++ y)
  zero : hits F u = 0
  walk : Follows M t u
  free : M.mate (terminal M t u) = none
  P : Versions m
  indices : ∀ i, i < m → (tr.IsMax i ↔ ∃ k, k < P.size ∧ P.atIdx k = i)
  gaps : GapBound F u.length w
  label : C × C → Nat
  cell : Nat → Nat
  trace : BoundaryTrace F w label cell
  localPhase : ∀ k, k < P.size → B (P.atIdx k) w → ∃ a b : Nat,
    (∀ e ∈ w, F e = true → a < label e ∧ label e ≤ b) ∧
    ∀ n, a < n → n ≤ b → n % P.size ≠ k

/-- Recover the exact maximizers and a witness-independent origin index.
This theorem exposes the tuple so that it can be transported unchanged. -/
theorem PhaseEvidence.fixed (H : PhaseEvidence m A B M F w)
    (factors : ∀ j, j < m → ∀ x y z, B j (x ++ (y ++ z)) → B j y)
    (unchanged : ∀ j, j < m → ∀ y, B j y → hits F y = 0 → A j y)
    {j : Nat} (hj : j < m) (hw : B j w) :
    FixedBlockData m A B F w H.u H.P (low (hits F w) H.cell) := by
  have between := old_factor factors unchanged H.factor H.zero
  have seen : ∃ i, i < m ∧ A i H.u := ⟨j,hj,between j hj hw⟩
  have exactP : ∀ i, i < m → (A i H.u ↔ ∃ k, k < H.P.size ∧ H.P.atIdx k = i) :=
    fun i hi => (H.tr.offered_iff_max H.walk H.free seen hi).trans (H.indices i hi)
  obtain ⟨r,hr,_⟩ := (exactP j hj).mp (between j hj hw)
  refine ⟨by omega, H.gaps, ?_, between, fun i hi => (exactP i hi).mp, ?_⟩
  · intro k hk
    exact (exactP _ (H.P.valid k hk)).mpr ⟨k,hk,rfl⟩
  · apply H.trace.avoid
    intro k hk hpost e he hf
    obtain ⟨a,b,inside,uncut⟩ := H.localPhase k hk hpost
    exact uncut _ (inside e he hf).1 (inside e he hf).2

def DroppedAt (m : Nat) (A B : Offers C) (M : Matching C) (e : C × C) (t : C) : Prop :=
  ∃ (T : TerminalTrace m A M t) (j : Nat), j < m ∧ T.IsMax j ∧
    ∀ v, B j v → e ∉ v

theorem DroppedAt.omit {t : C} {e : C × C}
    (h : DroppedAt m A B M e t) : Omission m A B M e t := by
  obtain ⟨T,j,hj,hm,drop⟩ := h
  apply T.omission hj hm
  intro x y hv
  exact drop _ hv (by simp)

/-- Factor closure in the new version, reversal in the old, and correctness
of the outward switches suffice for the membership part of split. -/
def assembleLocalRound
    (closed : PrefixClosed m A)
    (rev : ∀ i, i < m → ∀ x, A i x → A i (back x))
    (factors : ∀ j, j < m → ∀ x y z, B j (x ++ (y ++ z)) → B j y)
    (unchanged : ∀ j, j < m → ∀ y, B j y → hits F y = 0 → A j y)
    (drop : ∀ e, F e = true → DroppedAt m A B M e e.1 ∧ DroppedAt m A B M e e.2)
    (switches : ∀ j, j < m → ∀ x e y, B j (x ++ e :: y) →
      hits F x = 0 → F e = true → hits F y = 0 →
      Follows M e.1 (back x) ∧ Follows M e.2 y)
    (evidence : ∀ j, j < m → ∀ v, B j v → 2 ≤ hits F v →
      Nonempty (PhaseEvidence m A B M F v)) :
    LocalRound m A B where
  F := F
  M := M
  closed := closed
  unchanged := unchanged
  omitLeft := fun e he => (drop e he).1.omit
  omitRight := fun e he => (drop e he).2.omit
  split := by
    intro j hj x e y hv hx he hy
    have fx := factors j hj [] x (e :: y) hv
    have fy := factors j hj (x ++ [e]) y [] (by simpa using hv)
    have hs := switches j hj x e y hv hx he hy
    exact ⟨rev j hj x (unchanged j hj x fx hx),hs.1,unchanged j hj y fy hy,hs.2⟩
  block := by
    intro j hj v hv h2
    obtain ⟨H⟩ := evidence j hj v hv h2
    exact blockData_iff_fixed.mpr ⟨_,_,_,H.fixed factors unchanged hj hv⟩

end MISR.Walk
