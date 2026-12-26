module
public import BirthAutomatic
public import BirthFailure
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Sweeps Lax610153.Required
open Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement Lax610153.Update
open Lax610153.Spines Lax610153.Combs Lax610153.Deletions Lax610153Proofs
open Lax610153.Versions (Record Progress)
open Lax610153.StripFamily (Ready protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Lax610153.CyclicStrip Lax610153.CycleDivision

section
variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {d k n z : ℕ} {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {ι : Type} {S : ι → Segment} {t : State ι} {j : Rod}
    {e : Tick × Tick} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {M : Fin (m k) → Family (s k)}

/-- Exact criterion on a geometric transfer of an actual rod. Even
after recovering its birth data, Tracked has an independent spatial
requirement in every version where this edge was protected. -/
theorem ActualEdge.tracking (a : ActualEdge A r.R j e)
    (geo : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (bd : Bounded G H J K r.R u.R) (hk : 0 < k)
    (rd : ∀ v, Ready r (M v) z) (rows : NativeRows L M)
    (narrow : ∀ v C hc, Narrow (rows v C hc).book) :
    let F := change G J r.R u.R
    ∃ f, ActualEdge T u.R j f ∧ Sent (fromChange bd).send e f ∧
      ∀ v P number,
        Tracked (rows v) F f.1 f.2 P number ↔
          represented A r.R (protectedPairs (M v)) j ∧ NoMovingTurn (rows v) F f.1 f.2 := by
  intro F
  obtain ⟨f,b,c⟩ := a.transfer geo keep marks ok bd
  refine ⟨f,b,c,?_⟩
  intro v P number
  rw [tracked_iff (rd v).cycles.regular (narrow v) (scale_lt hk),
      a.represented_iff,sent_moved_iff bd c]
end

namespace Model
open MISR.Walk.Opened

/-- One fixed input label would have to pay in two different versions.
This is a refutation at the local division and row interface. -/
def Requires {s : ℕ} (w : Window s) {m : ℕ} (pos : 0 < m) (v : ℕ) : Prop :=
  moved w.F (protectedPairs w.M) (arrow w.t).1 (arrow w.t).2 ∧
  (∃ R : Opened.Run (sys pos w.t), R.path = [arrow w.t] ∧ R.permits v) ∧
  (∃ Z, Fitted (w.rows pos v) w.division Z) ∧
  (∀ Z, Fitted (w.rows pos v) w.division Z →
    ¬protectedPairs (Z.next w.M) (arrow w.t).1 (arrow w.t).2)

theorem obstruction {k : ℕ} (hk : 0 < k) :
    ∃ w : Window (s k), ∃ pos : 0 < m k,
      (∀ v, 1 < v → v < m k → Requires w pos v ∧
        ∀ P n, ¬Tracked (w.rows pos v) w.F (arrow w.t).1 (arrow w.t).2 P n) ∧
      ¬∃ L : CutLog (m k) Unit, ∀ v, 1 < v → v < m k → Requires w pos v →
        ∃ t, ((),t,v) ∈ L.events := by
  have high : 3 < m k := by unfold m; omega
  have lt := scale_lt hk
  obtain ⟨w⟩ := make (s:=s k) (by omega)
  have pos : 0 < m k := by omega
  have all (v : ℕ) (lo : 1 < v) (hi : v < m k) :
      Requires w pos v ∧
        ∀ P n, ¬Tracked (w.rows pos v) w.F (arrow w.t).1 (arrow w.t).2 P n := by
    obtain ⟨p,_,_,run,no,fit,del⟩ := w.failedRecovery pos v lt lo hi
    exact ⟨⟨p,run,fit,del⟩,no⟩
  refine ⟨w,pos,all,?_⟩
  rintro ⟨L,h⟩
  obtain ⟨_,a⟩ := h 2 (by decide) (by omega) (all 2 (by decide) (by omega)).1
  obtain ⟨_,b⟩ := h 3 (by decide) high (all 3 (by decide) high).1
  exact (by decide : 2 ≠ 3) (L.unique_version a b)
end Model
end MISR.Integration.Destination.Native
