module
public import MixedBound
@[expose] public section

namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Paths Lax610153.Predecessor Lax610153.Spines Lax610153.Combs
open Lax610153.Transfer Lax610153.Subdivision Lax610153.Versions Lax610153.Update
open Lax610153.StripFamily Lax610153.CycleDivision
open MISR.Walk.Overlay (oldOffers Staggered)
open MISR.Walk.Overlay.Cyclic (Catalog)

variable {a n : ℕ} {mate : Tick → Option Tick}
    {L : ℕ → MISR.Walk.Overlay.Layer ℝ (Set Cell) ℝ n mate}
    {M : Layer (s a)} {v : Fin (m a)}

theorem ringCap (read : Reads L v.val M)
    (books : Catalog (m a) L)
    (history : Staggered (Set Cell) ℝ (m a) (oldOffers L)) :
    ∀ C ∈ M.rings, C.len ≤ 2^(m a) := by
  intro C hc
  obtain ⟨j,t,live,eq⟩ := read.cycles C hc
  rw [eq]
  exact (strip_cap books history v j t live).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem sBounds (ha : 0 < a) : 1 ≤ s a ∧ s a ≤ 2^(m a) ∧ 1024 ≤ m a := by
  have hm : 1024 ≤ m a := by unfold m; omega
  refine ⟨(by omega : 1 ≤ m a).trans (m_le_s a),?_,hm⟩
  apply (Nat.pow_le_pow_left (m_le a) 2).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {z q b : ℕ}
    {r : Record A (m a) (s a)} {u : Record T (m a) (s a)}
    {ι : Type} [DecidableEq ι] {S : ι → Segment} {w t : State ι} {d : ℕ}

/-- No length, division, output storage or row bound is supplied by the caller. -/
theorem mixedOfReads (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u) (ready : Ready r M z)
    (read : Reads L v.val M) (books : Catalog (m a) L)
    (history : Staggered (Set Cell) ℝ (m a) (oldOffers L)) (ha : 0 < a)
    (src : previousSize A + r.D.ncard ≤ q) (hz : z ≤ 2*q) (spines : T.M.ncard ≤ b) :
    let F := change G J r.R u.R
    ∃ D, Division M.rings F D ∧ ∃ W, MixedOutput u M F D W ∧
      layerRows (transported M F D) W ≤ 2^(15*m a)*(q+b) := by
  obtain ⟨hs,top,hm⟩ := sBounds ha
  exact mixedBound step pr ready (pathCap read history) (ringCap read books history)
    hs top (Nat.le_refl _) hm src hz spines

end MISR.Integration.Destination
