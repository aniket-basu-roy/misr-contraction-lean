module
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Lax610153Proofs.StripDomain in Sándor Kisfaludi-Bak's
RectangleIndependentSet, commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f
(formalizers GPT-6.3 Astra and GPT-6.2 Sol). Read the target copies directly
from the two neighboring rows.
-/
public import Lax610153Proofs.StripDomain
public import SewCharts
public import RenderTiling
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.BandMaps Lax610153.Bands Lax610153.TimeRanges
open Lax610153.Strips Lax610153.Paths Lax610153.Walks Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (Record)
/-- The outgoing domain is covered by all forward nonterminal rows and
the opposite copies of all noninitial rows. -/
theorem strip_arrival {U : Set Strip} {D : Set Tick} {P : Lax610153.Walks.System}
    (p : Paired P) (til : Lax610153.Strips.Tiling D P U)
    (stays : ∀ x y, P x y → x ∈ D) (flip : ∀ x ∈ D, other x ∈ D) :
    arrivalCost P (2 * (locations U).ncard) := by
  let forward : Set (Strip × ℕ) := {q ∈ locations U | q.2 < q.1.len}
  let backward : Set (Strip × ℕ) := {q ∈ locations U | 0 < q.2}
  let direct (q : Strip × ℕ) := row q.1 q.2
  let reverse (q : Strip × ℕ) := other '' row q.1 q.2
  let F := direct '' forward ∪ reverse '' backward
  have subForward : forward ⊆ locations U := fun _ h => h.1
  have subBackward : backward ⊆ locations U := fun _ h => h.1
  have finiteForward := til.countable.subset subForward
  have finiteBackward := til.countable.subset subBackward
  refine ⟨F, (finiteForward.image direct).union (finiteBackward.image reverse), ?_, ?_, ?_, ?_⟩
  · have countForward := Set.ncard_le_ncard subForward til.countable
    have countBackward := Set.ncard_le_ncard subBackward til.countable
    calc
      F.ncard ≤ (direct '' forward).ncard + (reverse '' backward).ncard :=
        Set.ncard_union_le _ _
      _ ≤ forward.ncard + backward.ncard :=
        Nat.add_le_add (Set.ncard_image_le finiteForward) (Set.ncard_image_le finiteBackward)
      _ ≤ 2 * (locations U).ncard := by omega
  · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (til.valid q.1 hq.1.1).interval q.2 hq.1.2
    · exact flip_band ((til.valid q.1 hq.1.1).interval q.2 hq.1.2)
  · ext z
    constructor
    · intro hz
      obtain ⟨I, hI, mem⟩ := Set.mem_sUnion.mp hz
      rcases hI with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem
        have trace := (til.valid q.1 hq.1.1).trace x hx
        exact ⟨_, trace.1 q.2 hq.2⟩
      · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := mem
        have trace := (til.valid q.1 hq.1.1).trace x hx
        have next : q.2 - 1 + 1 = q.2 := by have := hq.2; omega
        have previous : q.2 - 1 < q.1.len := by have := hq.1.2; omega
        have edge := trace.1 (q.2 - 1) previous
        rw [next] at edge
        exact ⟨_, p.reverse _ _ edge⟩
    · rintro ⟨y, edge⟩
      obtain ⟨q, ⟨hq, mem | mem⟩, _⟩ := locate_unique til flip z (stays z y edge)
      · have nonterminal : q.2 < q.1.len := by
          by_contra! le
          obtain ⟨x, hx, eq⟩ := mem
          change q.1.route x q.2 = z at eq
          have last : q.2 = q.1.len := le_antisymm hq.2 le
          have trace := (til.valid q.1 hq.1).trace x hx
          exact trace.2.2 y (by rwa [← last, eq])
        exact Set.mem_sUnion.mpr ⟨direct q, Or.inl ⟨q, ⟨hq, nonterminal⟩, rfl⟩, mem⟩
      · have noninitial : 0 < q.2 := by
          by_contra! le
          obtain ⟨x, hx, eq⟩ := mem
          change q.1.route x q.2 = other z at eq
          have first : q.2 = 0 := Nat.eq_zero_of_le_zero le
          have trace := (til.valid q.1 hq.1).trace x hx
          exact trace.2.1 y (by rwa [← first, eq, other_other])
        exact Set.mem_sUnion.mpr
          ⟨reverse q, Or.inr ⟨q, ⟨hq, noninitial⟩, rfl⟩, other z, mem, other_other z⟩
  · rintro _ (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have t := til.valid q.1 hq.1.1
      refine ⟨_,_,(t.trace x hx).1 q.2 hq.2,(t.trace y hy).1 q.2 hq.2,?_⟩
      have h := (t.interval _ hq.2).fixed _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact ⟨h.1,congrArg Bool.not h.2⟩
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      have t := til.valid q.1 hq.1.1
      have next : q.2 - 1 + 1 = q.2 := Nat.sub_add_cancel hq.2
      have prev : q.2 - 1 < q.1.len := by have := hq.1.2; omega
      have u := (t.trace x hx).1 _ prev
      have v := (t.trace y hy).1 _ prev
      rw [next] at u v
      exact ⟨_,_,p.reverse _ _ u,p.reverse _ _ v,
        (t.interval _ prev.le).fixed _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩⟩

variable {B : Cell} {A : Source B} {m s n : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}

theorem arrival_path (common : Common L r) :
    arrivalCost (path L) (2 * (units L false).ncard) := by
  obtain ⟨U,til,cost,_⟩ := tiling common
  have stays (x y : Tick) (h : path L x y) : x ∈ pathDomain L := by
    obtain ⟨j,plain,t,ht,k,hk,⟨rfl,_⟩|⟨rfl,_⟩⟩ := h
    · exact ⟨⟨j,k,t,hk.le,ht,rfl⟩,only (j:=j) (i:=k) (t:=t) ⟨hk.le,ht,rfl⟩ plain⟩
    · exact ⟨⟨j,k+1,t,hk,ht,rfl⟩,only (j:=j) (i:=k+1) (t:=t) ⟨hk,ht,rfl⟩ plain⟩
  exact (strip_arrival (paired common) til stays (fun _ h => h)).mono
    (Nat.mul_le_mul_left 2 cost)


/-- Even a panel containing only isolated vertices has a live row at the
lower endpoint of its time range. The row fixes its panel throughout. -/
theorem panels_le_rows (own : Owns L (states r)) : A.U.ncard ≤ rowsAt L := by
  let read (q : Ticket n) := (L.rows q.1).panel q.2
  have sub : A.U ⊆ read '' (live L : Set (Ticket n)) := by
    intro C hc
    let x : Tick := ((C,r.R.lo C),false)
    have inside : x ∈ states r := ⟨hc,le_rfl,(r.range.range _ hc).le⟩
    obtain ⟨⟨j,i,t⟩,⟨hi,ht,eq⟩,_⟩ := (own x).mp inside
    have u := (unit_iff (L:=L) (j:=j) (i:=i) (b:=(L.rows j).cyclic)).mpr
      ⟨⟨t,ht⟩,hi,rfl⟩
    exact ⟨⟨j,i⟩,u.1,congrArg Prod.fst eq⟩
  have finite := (live L).finite_toSet
  apply (Set.ncard_le_ncard sub (finite.image read)).trans
  apply (Set.ncard_image_le finite).trans_eq
  rw [Set.ncard_coe_finset]
  have nd : (MISR.Walk.Overlay.liveIndices (fun j => (L.rows j).dom)).Nodup :=
    (List.nodup_finRange _).filter _
  simp only [live,Finset.card_sigma,Finset.card_range,List.sum_toFinset _ nd]
  rfl

end MISR.Integration.Destination.Native.Render
