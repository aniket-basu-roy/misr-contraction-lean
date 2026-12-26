module
public import PartialCover
@[expose] public section
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.Paths Lax610153.Strips Lax610153.ItineraryWindows
open Lax610153.CyclicStrip Lax610153.Predecessor Lax610153Proofs
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {t : ℝ} {i : ℕ} {x y : Tick}

open Lax610153.Returns MISR.Walk.Overlay.Cyclic


open Lax610153.CycleDivision MISR.Integration.RealPL

variable {C : Cycle s} {u : Fin s} {F : Finset (Set ℝ)}
    (a : RowChart m i L C) (mt : Mount a.book)

include mt in
/-- Split before requesting a regular representation. The estimated cuts
count indexed occurrences, even if several start at the same time. -/
theorem carve {ι : Type} (rows : LocalRows C) (V : Finset ι) (atTime : ι → ℝ) :
    ∃ u : Fin s, ∃ F : Finset (Set ℝ), ∃ T : Set ℝ → Fin s → Set ℝ,
      CoreFringe C.h C.num s u (time '' C.base) F ∧
      s * (V.filter (fun i => C.h (atTime i) ∉ block C.h C.num s u (atTime i))).card ≤ V.card ∧
      (∀ live : (middle u C).Nonempty, Regular (center u C) ∧
        (startCenter u a mt rows live).Available L) ∧
      (∀ W ∈ F, Border a W (T W)) ∧
      (∑ W ∈ F, {J | (∃ j, T W j = J) ∧ J.Nonempty}.ncard) ≤ 2*s ∧
      ∀ x y, Uncut C u x y → (a.book.F (x,y) = false ∨ Authorized a.book (x,y)) →
        Edges C u F T x y := by
  obtain ⟨r,G,split,small⟩ := trim_core rows.numbering (Nat.zero_lt_of_lt C.shift.isLt)
    (time_band rows.band) V atTime
  have all (W : Set ℝ) : ∃ table, W ∈ G → Border a W table := by
    by_cases w : W ∈ G
    · obtain ⟨t,h⟩ := border a mt split rows w
      exact ⟨t,fun _ => h⟩
    · exact ⟨fun _ => ∅,fun b => (w b).elim⟩
  choose table ht using all
  refine ⟨r,G,table,split,small,fun live => ⟨closed_center _ rows live,
    center_available _ a mt rows live⟩,ht,?_,fun _ _ => cover a split table ht⟩
  have sum := Finset.sum_le_sum (s:=G) (fun W _ => pieces_le (table W))
  rw [Finset.sum_const,smul_eq_mul] at sum
  exact sum.trans (Nat.mul_le_mul_right _ split.size)

end MISR.Integration.Destination.Native.Render
