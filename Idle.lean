module
/-
SPDX-License-Identifier: Apache-2.0
The local orientation and band argument adapts FirstStrip.lean from
Sándor Kisfaludi-Bak's RectangleIndependentSet, Lax 610153, commit
5efe45791efa80dfa1f3fb14acf38370afbe6f3f (Lean formalizers GPT-6.3
Astra and GPT-6.2 Sol). Here each panel of any source gets its own
empty path strip. We prove the exact row count for this entire family.
-/
public import Shadow
public import Lax610153Proofs.ChosenOrientation
public import Lax610153Proofs.ClockLaws
@[expose] public section

namespace MISR.Integration

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Bands Lax610153.Strips Lax610153.Predecessor
open Lax610153.Versions (Record base)
open Lax610153.StripFamily Lax610153.StripSchedule Lax610153.Levels
open Lax610153.Spines Lax610153.Required Lax610153.SweepCharges
open Lax610153Proofs

variable {B : Cell} {A : Source B} {m s h : ℕ} {ι : Type} {S : ι → Segment}

/-- The idle layer has one zero-step path strip per panel, with the
upstream spelling orientation chosen independently on each panel. -/
theorem idleTiling (r : Record A m s) :
    ∃ I, Tiling (states r) (idleLayer s).path I ∧ (locations I).ncard = A.U.ncard := by
  classical
  have paired : Paired (idleLayer s).path := by
    constructor <;> simp [idleLayer, Lax610153.Copies.PartialMatching]
  have emptyPath (x : Tick) : complete (idleLayer s).path 0 (fun _ => x) :=
    ⟨fun i hi => (Nat.not_lt_zero i hi).elim, fun _ e => e, fun _ e => e⟩
  have selected (C : Set Cell) : ∃ b : Bool, chosen 0 (fun _ => ((C, r.R.lo C), b)) := by
    rcases choose_orientation paired (fun _ _ edge => False.elim edge)
        (emptyPath ((C,r.R.lo C),false)) with forward | reverse
    · exact ⟨false, forward⟩
    · exact ⟨true, reverse⟩
  choose bit choice using selected
  let band (C : Set Cell) : Set Tick :=
    {x | x.1.1 = C ∧ x.2 = bit C ∧ time x ∈ Set.Icc (r.R.lo C) (r.R.hi C)}
  have bandOk (C : Set Cell) (hC : C ∈ A.U) : Band (band C) := by
    refine ⟨⟨((C, r.R.lo C), bit C), rfl, rfl, le_rfl, (r.range.range C hC).le⟩, ?_, ?_⟩
    · intro x hx y hy
      exact ⟨hx.1.trans hy.1.symm, hx.2.1.trans hy.2.1.symm⟩
    · intro x hx y hy z same xz zy
      exact ⟨same.1.symm.trans hx.1, same.2.symm.trans hx.2.1,
        hx.2.2.1.trans xz, zy.trans hy.2.2.2⟩
  let u (C : Set Cell) : Strip := ⟨band C, 0, fun x _ => x⟩
  have rowEq (C : Set Cell) (i : ℕ) : row (u C) i = band C := by simp [row, u]
  have valid (C : Set Cell) (hC : C ∈ A.U) : Lax610153.Strips.Path (idleLayer s).path (u C) := by
    refine ⟨fun _ _ => rfl, fun x _ => emptyPath x, ?_, ?_, ?_⟩
    · intro x hx
      have same : ∀ i ≤ 0, sameCopy ((C, r.R.lo C), bit C) ((u C).route x i) :=
        fun _ _ => ⟨hx.1.symm, hx.2.1.symm⟩
      exact (chosen_congr same).mp (choice C)
    · intro i _
      rw [rowEq]
      exact bandOk C hC
    · exact fun _ _ => ⟨id, id_clock, fun _ _ => rfl⟩
  let atZero (C : Set Cell) : Strip × ℕ := (u C,0)
  have loc : locations (u '' A.U) = atZero '' A.U := by
    ext ⟨w,i⟩
    constructor
    · rintro ⟨⟨C,hC,rfl⟩,le⟩
      exact ⟨C,hC,Prod.ext rfl (Nat.eq_zero_of_le_zero le).symm⟩
    · rintro ⟨C,hC,eq⟩
      change (u C, 0) = (w, i) at eq
      cases eq
      exact ⟨⟨C,hC,rfl⟩,le_rfl⟩
  have inj : Set.InjOn atZero A.U := by
    intro C hC D _ eq
    obtain ⟨x,hx⟩ := (bandOk C hC).nonempty
    have eqBand : band C = band D := congrArg (fun p : Strip × ℕ => p.1.start) eq
    have hy : x ∈ band D := eqBand ▸ hx
    exact hx.1.symm.trans hy.1
  refine ⟨u '' A.U, ?_, by rw [loc, inj.ncard_image]⟩
  refine ⟨A.finite.image _, ?_, ?_, ?_, by rw [loc]; exact A.finite.image _⟩
  · rintro _ ⟨C,hC,rfl⟩
    exact valid C hC
  · rintro _ ⟨C,hC,rfl⟩ i _ x hx
    rw [rowEq] at hx
    refine ⟨hx.1.symm ▸ hC, ?_⟩
    rw [hx.1]
    exact hx.2.2
  · intro z hz
    let x : Tick := (z.1,bit z.1.1)
    have inside : x ∈ band z.1.1 := ⟨rfl, rfl, hz.2⟩
    refine ⟨atZero z.1.1, ⟨?_, x, inside, rfl⟩, ?_⟩
    · rw [loc]
      exact ⟨_,hz.1,rfl⟩
    · rintro p ⟨hp, y, hy, pos⟩
      rw [loc] at hp
      obtain ⟨C,_,rfl⟩ := hp
      have yz : y.1 = z.1 := pos
      have cy : y.1.1 = C := hy.1
      exact congrArg atZero (cy.symm.trans (congrArg Prod.fst yz))

end MISR.Integration
