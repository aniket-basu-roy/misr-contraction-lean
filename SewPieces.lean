module
public import SewSharp
public import FuseAll
@[expose] public section

/-! Assemble all pending fragments after the last contraction. The price
counts each original cyclic slot once, including slots whose center is empty. -/
namespace MISR.Integration.Destination.Native.Render.Pieces
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.Spines Lax610153.Levels
open MISR.Walk MISR.Walk.Overlay
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {A : Source B} {n k i : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A (m k) (s k)}
    {t : Level S B (m k) (s k)} {X : ℕ → Space n mate}

theorem arrival (f : Pieces L (m k) i (s k))
    (common : Common L r)
    (limit : ∀ j, (L.rows j).cyclic = true → (∃ t, (L.rows j).dom t) →
      (L.rows j).d+1 ≤ 2^(m k)) :
    arrivalCost (shape f).path (Sewing.charge k L) := by
  let b := 2 * (s k * (2 * 2^(m k)))
  have one (j : Loop L) (_ : j ∈ (Set.univ : Set (Loop L))) : arrivalCost (f j).P b := by
    have len : (f j).C.len ≤ 2^(m k) := by
      rw [← (f j).length]
      exact limit j.val j.property.2 j.property.1
    exact (f j).cost.mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ len)))
  have ends := arrival_union_le Set.finite_univ (fun j => (f j).P) one
  simp only [Set.mem_univ, true_and, Set.ncard_univ] at ends
  have low : (units L false).ncard ≤ rowsAt L :=
    (Nat.le_add_right _ _).trans_eq (units_sum L)
  exact (arrival_or (arrival_path common) ends).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ low) (Nat.mul_le_mul_right _ (loops_le L)))

theorem stage (hk : 0 < k) (limit : Reseal.Limit (m k) X)
    (hist : Staggered (Set Cell) ℝ (m k) (oldOffers X))
    (common : ∀ x y, mate x = some y → t.book.P x y)
    (own : ∀ v : Fin (m k), Owns (X v.val) (states t.book))
    (sound : ∀ v : Fin (m k), Sound (X v.val) t.book)
    (f : ∀ v : Fin (m k), Pieces (X v.val) (m k) v.val (s k)) :
    ∃ F : Stage t, (∀ v e, Kept (X v.val) (f v) e → F.kept v e) ∧
      Plan.Round.total (m k) F.L ≤ 2^(13*m k)*Plan.Round.total (m k) X := by
  have one (v : Fin (m k)) :
      ∃ a : Sewing (X v.val) t.book v.val,
        (∀ e, Global.Safe a.chart e ↔ Global.Safe (atlas (f v)) e) ∧
          a.cost ≤ Sewing.extent k (X v.val) := by
    have cap : ∀ C ∈ (shape (f v)).rings, C.len ≤ 2^(m k) := by
      rintro _ ⟨j,rfl⟩
      change ((f v) j.val).C.len ≤ _
      rw [← ((f v) j.val).length]
      exact limit v _ j.val.property.2 j.val.property.1
    obtain ⟨pair,sub,few⟩ := lift_path_system (v:=v) (sound v) hist (rev (f v)) (lift (f v))
    exact Sewing.ofArrival (atlas (f v)) (installed (f v)) cap
      (rings (f v) (own v) (sound v)) pair sub (away (f v)) (lift (f v))
      (arrival (r:=t.book) (f v) common (limit v)) few (own v) (count (f v))
  choose a eq size using one
  obtain ⟨F,kept,small,_,_⟩ := Sewing.stage (h:=t) hk hist sound a
  exact ⟨F,fun v e h => (kept v e).mpr ((eq v e).mpr (safe (f v) h)),
    small.trans (Sewing.tight (t:=t) hk limit hist a size)⟩

end MISR.Integration.Destination.Native.Render.Pieces
