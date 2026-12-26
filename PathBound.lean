module
/-
SPDX-License-Identifier: Apache-2.0
Based on transferred_paths in FamilyTransfer.lean in Sándor Kisfaludi-Bak's
RectangleIndependentSet, Lax 610153, commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f
(Lean formalizers GPT-6.3 Astra and GPT-6.2 Sol). We separate the old
path relation from the cycles and replace the old numerical recurrence
by a cap from the simultaneous walk invariant.
-/
public import Lax610153Proofs.MoveStrips
public import Lax610153Proofs.TransferBreak
public import Lax610153Proofs.JoinPairs
public import Lax610153.StripBounds
public import ReadLayer
@[expose] public section

namespace MISR.Integration.Destination
open Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies Lax610153.Bands Lax610153.Predecessor
open Lax610153.Strips Lax610153.BandMaps Lax610153.Refinement Lax610153.StripBounds
open Lax610153.Spines Lax610153.Combs Lax610153.Extensions
open Lax610153.Transfer Lax610153.Subdivision Lax610153.Versions Lax610153.Update
open scoped Classical

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {m s z k : ℕ}
    {r : Record A m s} {u : Record T m s} {P : Lax610153.Walks.System}

noncomputable def pathBudget (r : Record A m s) (u : Record T m s) (z a k : ℕ) :=
  (k+1)^2 * chartSize u (a + chartSize r z + a)

/-- Every positive walk lifts to an old walk of the same length.
No assumption about continuity of the old lifts across a split is used. -/
theorem movedShort {F : Lax610153.Walks.System}
    (proj : Projects F) (few : short P k) : short (moved F P) k := by
  intro n a ha
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨b,hb,_⟩ := moved_interior proj (follows_journey ha)
    exact few _ b hb

/-- This tiling covers the entire destination. A tick without any
incident transported path edge occurs in a singleton path fibre. -/
theorem pathBound (tr : Transfers G H J) (h : Bounded G H J K r.R u.R)
    (extendsOld : ∀ x y, moved (change G J r.R u.R) r.P x y → u.P x y)
    (pair : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (dom : domainCost P z) (few : short P k) :
    let Q := moved (change G J r.R u.R) P
    Paired Q ∧ (∀ x y, Q x y → u.P x y) ∧ short Q k ∧
    ∃ W, Tiling (states u) Q W ∧ (∀ w ∈ W, w.len ≤ k) ∧
      (locations W).ncard ≤ pathBudget r u z (links G).ncard k := by
  intro Q
  have sub' (x y) (e : Q x y) : u.P x y := by
    obtain ⟨a,b,ax,by',ab⟩ := e
    exact extendsOld _ _ ⟨a,b,ax,by',sub _ _ ab⟩
  have pair' : Paired Q := moved_matching h.transfer pair
  have few' : short Q k := movedShort (project_steps h.transfer h.positions) few
  have old := cost_from_domain r pair sub dom
  have cost := domain_from_cost (move_cost (cost_transfer tr h) old)
  exact ⟨pair',sub',few',tile_by_cost u pair' sub' cost few'⟩


/-- Each old path traversal is an offered word. A single witnessing
version yields the new binary bound without the upstream walk base. -/
theorem pathCap {a n : ℕ} {mate : Tick → Option Tick}
    {L : ℕ → MISR.Walk.Overlay.Layer ℝ (Set Cell) ℝ n mate}
    {M : Lax610153.StripFamily.Layer (MISR.Integration.s a)}
    {v : Fin (MISR.Integration.m a)}
    (read : Reads L v.val M)
    (history : MISR.Walk.Overlay.Staggered (Set Cell) ℝ
      (MISR.Integration.m a) (MISR.Walk.Overlay.oldOffers L)) :
    short M.path (2^(MISR.Integration.m a)) := by
  intro d t ht
  let V : MISR.Walk.Versions (MISR.Integration.m a) :=
    ⟨1, fun _ => v.val, by intro i j hi hj _; omega, fun _ _ => v.isLt⟩
  have cap := history.bound V _ (show 0 < 1 by decide) (fun _ _ => read.path_word ht)
  simp only [V,MISR.Walk.Overlay.rowWord,List.length_map,List.length_range] at cap
  exact (Nat.le_succ _).trans (cap.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

/-- The budget is linear in the old size and the new spine count. The
two arithmetic inputs are the upstream step and record inequalities. -/
theorem pathBudget_le {q b a : ℕ}
    (src : previousSize A + r.D.ncard ≤ q) (hz : z ≤ 2*q)
    (step : a ≤ 476 * previousSize A + 28624 * b)
    (next : previousSize T + u.D.ncard ≤ r.D.ncard + 952 * previousSize A + 57248 * b)
    (hk : k ≤ 2^m) :
    pathBudget r u z a k ≤ 2^(2*m+24) * (q+b) := by
  have size : chartSize u (a + chartSize r z + a) ≤ 2^22 * (q+b) := by
    unfold chartSize
    unfold previousSize at src step next
    omega
  have high : k+1 ≤ 2^(m+1) := by
    have := Nat.pow_pos (n := m) (by decide : 0 < 2)
    rw [Nat.pow_succ]
    omega
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left high 2) size).trans
  rw [← Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_add,show (m+1)*2+22 = 2*m+24 by omega]

end MISR.Integration.Destination
