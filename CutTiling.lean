module
/-
SPDX-License-Identifier: Apache-2.0
Adapted from MixedBound.lean and the transfer arguments in ActiveProjection,
SliceSeparation and FamilyTransfer from Sándor Kisfaludi-Bak's
RectangleIndependentSet, Lax 610153, commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f
(Lean formalizers GPT-6.3 Astra and GPT-6.2 Sol). Here the domains of the
opened pieces are subdivided again before transfer. The refined pieces
need only be intervals. They need not contain a whole upstream block.
-/
public import CutPrice
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies Lax610153.Bands Lax610153.Predecessor
open Lax610153.Strips Lax610153.BandMaps Lax610153.Refinement Lax610153.StripBounds
open Lax610153.Spines Lax610153.Combs Lax610153.Extensions Lax610153.RowAccounting
open Lax610153.Transfer Lax610153.Subdivision Lax610153.Versions Lax610153.Update
open Lax610153.StripFamily Lax610153.CycleDivision Lax610153.CyclicStrip

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {m s z k q b : ℕ}
    {r : Record A m s} {u : Record T m s} {F : Lax610153.Walks.System}
    {ι : Type} [DecidableEq ι] {S : ι → Segment} {w t : State ι} {d : ℕ}
    {M : Family s} {D : Set (Slice s)}

/-- An s-way subdivision raises the term for the opened windows by a
factor of at most s. The old path relation is charged only once. -/
theorem splitCost (ready : Ready r M z) (div : Division M.rings F D) (Z : Split F D)
    (cap : ∀ C ∈ M.rings, C.len ≤ k) :
    domainCost (Z.rel M) (z + (D.ncard*s)*(2*k)) := by
  have sub : openedSet F D ⊆ D := fun _ h => h.1
  let Q (p : Slice s) (j : Fin s) := edges p.1 (part p.1 (Z.cell p j))
  have one (p : Slice s) (hp : p ∈ openedSet F D) :
      domainCost (fun x y => ∃ j, Q p j x y) (s*(2*k)) := by
    have member := div.parent p hp.1
    have each (j : Fin s) (_ : j ∈ (Set.univ : Set (Fin s))) :
        domainCost (Q p j) (2*k) :=
      domain_raise (part_cost_of_connected (ready.cycles.regular _ member)
        (Z.convex p hp j) ((Z.inside p hp j).trans (div.whole p hp.1).2.2.1))
        (Nat.mul_le_mul_left 2 (cap p.1 member))
    simpa only [Set.mem_univ, true_and, Set.ncard_univ, Nat.card_fin] using
      (domain_union_le (Set.finite_univ : (Set.univ : Set (Fin s)).Finite) (Q p) each)
  refine domain_or ready.cost (domain_raise
    (domain_union_le (div.finite.subset sub) (fun p x y => ∃ j, Q p j x y) one) ?_)
  rw [Nat.mul_assoc D.ncard]
  exact Nat.mul_le_mul_right _ (Set.ncard_le_ncard sub div.finite)

theorem splitPair (ready : Ready r M z) (div : Division M.rings F D) (Z : Split F D) :
    Paired (Z.rel M) ∧ ∀ x y, Z.rel M x y → r.P x y := by
  have sub (x y : Tick) (h : Z.rel M x y) := (active_pair ready div).2 x y (Z.sub M h)
  refine ⟨⟨?_,⟨fun _ _ _ h g => r.pairs.matching.1 _ _ _ (sub _ _ h) (sub _ _ g),
    fun _ _ _ h g => r.pairs.matching.2 _ _ _ (sub _ _ h) (sub _ _ g)⟩,
    fun _ h => r.pairs.different _ (sub _ _ h)⟩,sub⟩
  rintro x y (e | ⟨p,hp,j,e⟩)
  · exact .inl (ready.paired.reverse _ _ e)
  · exact .inr ⟨p,hp,j,Or.symm e⟩

theorem splitReady (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u) (ready : Ready r M z)
    (div : Division M.rings (change G J r.R u.R) D)
    (Z : Split (change G J r.R u.R) D) (hs : 1 ≤ s)
    (cap : ∀ C ∈ M.rings, C.len ≤ k) :
    Ready u (Z.next M) (mixedPrice r z (links G).ncard k (D.ncard*s)) := by
  obtain ⟨rings,le⟩ := frozen_rings step pr ready.cycles div
  obtain ⟨pair,sub⟩ := splitPair ready div Z
  have cost := cost_from_domain r pair sub (splitCost ready div Z cap)
  have movedCost := domain_from_cost (move_cost (cost_transfer step.transfer pr.bounded) cost)
  refine ⟨rings, moved_matching pr.bounded.transfer pair, ?_, ?_,
    domain_raise movedCost (Nat.le_add_right _ _),
    le.trans ((Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_left _ _))⟩
  · rintro x y ⟨a,b,ax,by',ab⟩
    rw [pr.common]
    exact Or.inl ⟨a,b,ax,by',sub _ _ ab⟩
  · rintro x y ⟨a,b,ax,by',ab⟩
    exact frozen_away (E := fun _ _ => False) ready div pr.bounded.positions
      (fun _ _ _ _ h => h.elim id id) (Or.inl ⟨a,b,ax,by',Z.sub M ab⟩)

/-- Restore the path tiling after a native subdivision. The row estimate
uses the same exponent as the coarser mixed bound. -/
theorem splitBound (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u) (ready : Ready r M z)
    (few : short M.path k) (cap : ∀ C ∈ M.rings, C.len ≤ k)
    (hs : 1 ≤ s) (top : s ≤ 2^m) (hk : k ≤ 2^m) (hm : 1024 ≤ m)
    (src : previousSize A + r.D.ncard ≤ q) (hz : z ≤ 2*q) (spines : T.M.ncard ≤ b)
    (make : ∀ D, Division M.rings (change G J r.R u.R) D →
      Classified (change G J r.R u.R) D → Split (change G J r.R u.R) D) :
    let F := change G J r.R u.R
    ∃ D, ∃ div : Division M.rings F D, ∃ why : Classified F D, ∃ W,
      let Z := make D div why
      Ready u (Z.next M) (2 * layerRows (Z.next M) W) ∧
      Tiling {x ∈ states u | ¬onRing (frozen F D) x} (moved F (Z.rel M)) W ∧
      layerRows (Z.next M) W ≤ 2^(15*m)*(q+b) := by
  intro F
  obtain ⟨I,test⟩ := panel_tests step.transfer pr.bounded
  obtain ⟨D,div,why,size⟩ :=
    classifiedDivision r _ ready.cycles step.transfer pr.bounded pr.projection test
  let Z := make D div why
  have count := all_hits r _ ready.cycles cap test
  have cost := splitReady step pr ready div Z hs cap
  obtain ⟨small,high⟩ := transferredShort ready div pr.bounded.transfer pr.bounded.positions few cap hs
  have shrunk : short (Z.next M).path (s*k) := by
    intro n a f
    apply small n a
    intro j hj
    obtain ⟨x,y,hx,hy,e⟩ := f j hj
    exact ⟨x,y,hx,hy,Z.sub M e⟩
  obtain ⟨W,til,_,rows⟩ := restore_tiling u cost high shrunk
  refine ⟨D,div,why,W,readyOfTiling cost.cycles cost.paired cost.sub cost.away til,til,?_⟩
  have old := Nat.mul_le_mul_right k ready.count
  have hr := ready.count
  have inc := step.count
  have out := pr.count
  apply (Nat.add_le_add rows (slot_count cost high).2.2).trans
  exact splitPrice_le src hz (by omega) (by omega) hk hm top (by omega)

end MISR.Integration.Destination.Native
