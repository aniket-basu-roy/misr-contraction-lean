module
/-
SPDX-License-Identifier: Apache-2.0
Adapts the division and transferred_paths arguments from FamilyTransfer.lean
in Sándor Kisfaludi-Bak's RectangleIndependentSet, Lax 610153, commit
5efe45791efa80dfa1f3fb14acf38370afbe6f3f (Lean formalizers GPT-6.3 Astra
and GPT-6.2 Sol). The construction here stops before insertion. It
combines the saved cycles with paths on their exact complement.
-/
public import Classified
public import MixedPrice
public import Ready
public import Lax610153Proofs.FamilyTransfer
public import Lax610153Proofs.RenderSize
@[expose] public section

namespace MISR.Integration.Destination
open Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies Lax610153.Bands Lax610153.Predecessor
open Lax610153.Strips Lax610153.BandMaps Lax610153.Refinement Lax610153.StripBounds
open Lax610153.Spines Lax610153.Combs Lax610153.Extensions Lax610153.RowAccounting
open Lax610153.Transfer Lax610153.Subdivision Lax610153.Versions Lax610153.Update
open Lax610153.StripFamily Lax610153.CycleDivision Lax610153.CyclicStrip
open scoped Classical

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {m s z k q b : ℕ}
    {r : Record A m s} {u : Record T m s} {F : Lax610153.Walks.System}
    {ι : Type} [DecidableEq ι] {S : ι → Segment} {w t : State ι} {d : ℕ}
    {M : Layer s} {D : Set (Slice s)}

noncomputable def transported (M : Layer s) (F : Lax610153.Walks.System)
    (D : Set (Slice s)) : Layer s := ⟨moved F (active M F D), frozen F D⟩

/-- The upstream 'certified' relation on a cycle can include formal
edges across an old gap. Keep it distinct from 'protectedPairs'. -/
def allPairs (M : Layer s) : Lax610153.Walks.System :=
  fun x y => M.path x y ∨ ∃ C ∈ M.rings, edges C C.base x y

structure MixedOutput (u : Record T m s) (M : Layer s) (F : Lax610153.Walks.System)
    (D : Set (Slice s)) (W : Set Strip) : Prop where
  classified : Classified F D
  ready : Ready u (transported M F D) (2 * layerRows (transported M F D) W)
  tiling : Tiling {x ∈ states u | ¬onRing (frozen F D) x} (moved F (active M F D)) W
  retained : ∀ x y, moved F (protectedPairs M) x y → protectedPairs (transported M F D) x y
  projection : ∀ x y, protectedPairs (transported M F D) x y → moved F (allPairs M) x y
  lift : ∀ x n, 0 < n → certified (transported M F D) x n → ∃ a, F a x ∧ certified M a n

theorem projectAll (div : Division M.rings F D) (mf : PartialMatching F)
    (x y : Tick) (h : allPairs (transported M F D) x y) : moved F (allPairs M) x y := by
  rcases h with ⟨a,b,ax,by',step⟩ | ⟨_,⟨p,hp,rfl⟩,e⟩
  · refine ⟨a,b,ax,by',?_⟩
    rcases step with e | ⟨p,hp,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨p.1,div.parent _ hp.1,edges_weaken (fun _ i => i.1) e⟩
  · rw [edges_transport hp.2.2 mf] at e
    obtain ⟨a,b,ax,by',e⟩ := e
    exact ⟨a,b,ax,by',Or.inr ⟨p.1,div.parent _ hp.1,edges_weaken (fun _ i => i.1) e⟩⟩

theorem transferCert (ready : Ready r M z) (div : Division M.rings F D)
    (mf : PartialMatching F) (pres : preservesPositions F)
    (x : Tick) (n : ℕ) (pos : 0 < n) (cert : certified (transported M F D) x n) :
    ∃ a, F a x ∧ certified M a n := by
  obtain ⟨a,rfl,run | run⟩ := cert
  · exact active_lift ready div mf pres (project_steps mf pres) n _ _ pos (follows_journey run)
  · exact (frozen_walk div (project_steps mf pres) mf pos run).2

theorem transferReady (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u)
    (ready : Ready r M z) (div : Division M.rings (change G J r.R u.R) D)
    (cap : ∀ C ∈ M.rings, C.len ≤ k) :
    let F := change G J r.R u.R
    Ready u (transported M F D) (mixedPrice r z (links G).ncard k D.ncard) := by
  intro F
  obtain ⟨rings,le⟩ := frozen_rings step pr ready.cycles div
  obtain ⟨pair,sub⟩ := active_pair ready div
  have cost := cost_from_domain r pair sub (active_cost ready div cap (Nat.le_refl _))
  have movedCost := domain_from_cost (move_cost (cost_transfer step.transfer pr.bounded) cost)
  refine ⟨rings, moved_matching pr.bounded.transfer pair, ?_, ?_,
    domain_raise movedCost (Nat.le_add_right _ _), le.trans (Nat.le_add_left _ _)⟩
  · rintro x y ⟨a,b,ax,by',ab⟩
    rw [pr.common]
    exact Or.inl ⟨a,b,ax,by',sub _ _ ab⟩
  · intro x y e
    exact frozen_away (E := fun _ _ => False) ready div pr.bounded.positions
      (fun _ _ _ _ h => h.elim id id) (Or.inl e)

theorem transferredShort (ready : Ready r M z) (div : Division M.rings F D)
    (mf : PartialMatching F) (pres : preservesPositions F)
    (few : short M.path k) (cap : ∀ C ∈ M.rings, C.len ≤ k) (hs : 1 ≤ s) :
    short (transported M F D).path (s*k) ∧
    (∀ C ∈ (transported M F D).rings, C.len ≤ s*k) := by
  have high : k ≤ s*k := Nat.le_mul_of_pos_left _ hs
  constructor
  · intro n a run
    by_cases pos : 0 < n
    · rcases active_run ready div mf pres pos run with path | ⟨p,hp,walk⟩
      · exact (movedShort (project_steps mf pres) few _ _ path).trans high
      · exact (div.opened _ hp.1 hp.2 _ _ walk).trans
          (Nat.mul_le_mul_left _ (cap _ (div.parent _ hp.1)))
    · omega
  · rintro _ ⟨p,hp,rfl⟩
    exact (cap _ (div.parent _ hp.1)).trans high

theorem mixedBound (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u) (ready : Ready r M z)
    (few : short M.path k) (cap : ∀ C ∈ M.rings, C.len ≤ k)
    (hs : 1 ≤ s) (top : s ≤ 2^m) (hk : k ≤ 2^m) (hm : 1024 ≤ m)
    (src : previousSize A + r.D.ncard ≤ q) (hz : z ≤ 2*q) (spines : T.M.ncard ≤ b) :
    let F := change G J r.R u.R
    ∃ D, Division M.rings F D ∧ ∃ W, MixedOutput u M F D W ∧
      layerRows (transported M F D) W ≤ 2^(15*m)*(q+b) := by
  intro F
  obtain ⟨I,test⟩ := panel_tests step.transfer pr.bounded
  obtain ⟨D,div,why,size⟩ :=
    classifiedDivision r _ ready.cycles step.transfer pr.bounded pr.projection test
  have count := all_hits r _ ready.cycles cap test
  have cost := transferReady step pr ready div cap
  obtain ⟨small,high⟩ := transferredShort ready div pr.bounded.transfer pr.bounded.positions few cap hs
  obtain ⟨W,til,_,rows⟩ := restore_tiling u cost high small
  refine ⟨D,div,W,⟨why,readyOfTiling cost.cycles cost.paired cost.sub cost.away til,til,
    fun _ _ e => protect_transfer div pr.bounded.transfer e,?_,
    transferCert ready div pr.bounded.transfer pr.bounded.positions⟩,?_⟩
  · intro x y p
    apply projectAll div pr.bounded.transfer
    rcases p with e | ⟨C,hC,_,_,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨C,hC,edges_weaken (fun _ h => h.1) e⟩
  · have old := Nat.mul_le_mul_right k ready.count
    have hr := ready.count
    have inc := step.count
    have out := pr.count
    apply (Nat.add_le_add rows (slot_count cost high).2.2).trans
    exact mixedPrice_le src hz (by omega) (by omega) hk hm top (by omega)


/-- Exact account of protection. Additional protected pairs, when
present, come from formal edges of opened slices. Endpoints shared
with a saved slice cannot supply such an edge. -/
theorem protected_iff (div : Division M.rings F D) (mf : PartialMatching F) (x y : Tick) :
    protectedPairs (transported M F D) x y ↔
      moved F (protectedPairs M) x y ∨ ∃ p ∈ openedSet F D, moved F (piece p) x y := by
  constructor
  · rintro (⟨a,b,ax,by',h⟩ | ⟨_,⟨p,hp,rfl⟩,e⟩)
    · rcases h with h | ⟨p,hp,h⟩
      · exact Or.inl ⟨a,b,ax,by',Or.inl h⟩
      · exact Or.inr ⟨p,hp,a,b,ax,by',h⟩
    · rw [guard_transport (div.whole _ hp.1) hp.2.2 mf] at e
      obtain ⟨a,b,ax,by',z,hz,g⟩ := e
      exact Or.inl ⟨a,b,ax,by',Or.inr
        ⟨p.1,div.parent _ hp.1,z,(div.whole _ hp.1).2.2.1 hz,g⟩⟩
  · rintro (e | ⟨p,hp,a,b,ax,by',step⟩)
    · exact protect_transfer div mf e
    · exact Or.inl ⟨a,b,ax,by',Or.inr ⟨p,hp,step⟩⟩

end MISR.Integration.Destination
