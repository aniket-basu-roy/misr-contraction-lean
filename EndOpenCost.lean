module
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Lax610153Proofs.PartCost in Sándor Kisfaludi-Bak's
RectangleIndependentSet, commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f
(formalizers GPT-6.3 Astra and GPT-6.2 Sol). The cost proof requires only
local clocks. The clipped interval need not be a union of whole blocks.
-/
public import PartialResult
public import SewArrival
public import Lax610153Proofs.TrimBand
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.Bands Lax610153.BandMaps Lax610153.CyclicStrip Lax610153.ItineraryWindows
open Lax610153.TimeRanges Lax610153.Walks Lax610153Proofs
open MISR.Integration.RealPL

/-- The occupied edge endpoints of a connected parameter slice are covered
by one interval on each incoming or outgoing copy per row. -/
theorem part_arrival_of_local_rows {s : ℕ} {C : Cycle s} {W : Set ℝ}
    (c : LocalRows C) (order : W.OrdConnected) (sub : W ⊆ time '' C.base) :
    arrivalCost (edges C (part C W)) (2 * C.len) := by
  classical
  let departures (i : Fin C.len) := if i.val + 1 = C.len then W ∩ C.h ⁻¹' W else W
  let arrivals (j : Fin C.len) := if j.val = 0 then W ∩ C.h.symm ⁻¹' W else W
  have departure_iff (i : Fin C.len) (x : Tick) :
      x ∈ part C (departures i) ↔ x ∈ part C W ∧ (i.val + 1 = C.len → C.h (time x) ∈ W) := by
    by_cases last : i.val + 1 = C.len <;> simp [departures, last, part, and_assoc]
  have arrival_iff (j : Fin C.len) (y : Tick) :
      y ∈ part C (arrivals j) ↔ y ∈ part C W ∧ (j.val = 0 → C.h.symm (time y) ∈ W) := by
    by_cases first : j.val = 0 <;> simp [arrivals, first, part, and_assoc]
  have active (i j : Fin C.len) {x y : Tick} (hx : x ∈ part C W) (hy : y ∈ part C W)
      (step : advance C x i y j) : x ∈ part C (departures i) ∧ y ∈ part C (arrivals j) := by
    rw [departure_iff, arrival_iff]
    rcases step with ⟨before, _, next⟩ | ⟨last, t, first⟩
    · exact ⟨⟨hx, fun h => (before.ne h).elim⟩, ⟨hy, fun h => by omega⟩⟩
    · exact ⟨⟨hx, fun _ => t ▸ hy.2⟩, ⟨hy, fun _ => by
        rw [t, C.h.symm_apply_apply]
        exact hx.2⟩⟩
  have next (i : Fin C.len) {x : Tick} (hx : x ∈ part C (departures i)) :
      ∃ y ∈ part C W, ∃ j < C.len, advance C x i y j := by
    obtain ⟨hx, allowed⟩ := (departure_iff i x).mp hx
    by_cases last : i.val + 1 = C.len
    · obtain ⟨y, hy, t⟩ := sub (allowed last)
      exact ⟨y, ⟨hy, show time y ∈ W from t.symm ▸ allowed last⟩, 0, c.positive, Or.inr ⟨last, t, rfl⟩⟩
    · have before : i.val + 1 < C.len := lt_of_le_of_ne i.isLt last
      exact ⟨x, hx, i.val + 1, before, Or.inl ⟨before, rfl, rfl⟩⟩
  have previous (j : Fin C.len) {y : Tick} (hy : y ∈ part C (arrivals j)) :
      ∃ x ∈ part C W, ∃ i < C.len, advance C x i y j := by
    obtain ⟨hy, allowed⟩ := (arrival_iff j y).mp hy
    by_cases first : j.val = 0
    · obtain ⟨x, hx, t⟩ := sub (allowed first)
      have timeEq : time y = C.h (time x) := by rw [t, C.h.apply_symm_apply]
      have pos := c.positive
      exact ⟨x, ⟨hx, show time x ∈ W from t.symm ▸ allowed first⟩, C.len - 1, by omega,
        Or.inr ⟨by omega, timeEq, first⟩⟩
    · exact ⟨y, hy, j.val - 1, by omega, Or.inl ⟨by omega, rfl, by omega⟩⟩
  let interval (p : Fin C.len × Bool) := if p.2 then arrivals p.1 else departures p.1
  let endpoint (p : Fin C.len × Bool) (x : Tick) :=
    if p.2 then other (C.row p.1 x) else C.row p.1 x
  have clip (f : ℝ ≃o ℝ) (keep : Prop) [Decidable keep] :
      (if keep then W ∩ f ⁻¹' W else W).OrdConnected ∧
        (if keep then W ∩ f ⁻¹' W else W) ⊆ time '' C.base := by
    by_cases hk : keep
    · simpa only [if_pos hk] using
        And.intro (order.inter (order.preimage_mono f.monotone)) (Set.inter_subset_left.trans sub)
    · simpa only [if_neg hk] using And.intro order sub
  have info (p : Fin C.len × Bool) : (interval p).OrdConnected ∧ interval p ⊆ time '' C.base := by
    obtain ⟨i, side⟩ := p
    cases side
    · exact clip C.h (i.val + 1 = C.len)
    · exact clip C.h.symm (i.val = 0)
  have localMap (p : Fin C.len × Bool) : LocalMap C.base (endpoint p) := by
    obtain ⟨i, side⟩ := p
    have m := c.maps i i.isLt
    cases side
    · exact m
    · exact ⟨fun x hx y hy =>
        ⟨(m.fixed x hx y hy).1, congrArg Bool.not (m.fixed x hx y hy).2⟩, m.read⟩
  let row (p : Fin C.len × Bool) := endpoint p '' part C (interval p)
  let F := {K ∈ Set.range row | K.Nonempty}
  have rangeFinite : (Set.range row).Finite := Set.finite_range row
  have included : F ⊆ Set.range row := fun _ hK => hK.1
  have count : (Set.range row).ncard ≤ 2 * C.len := by
    simpa only [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.mul_comm C.len 2] using
      (Set.ncard_image_le (f := row) (s := Set.univ) Set.finite_univ)
  have membership (p : Fin C.len × Bool) {x : Tick} (hx : x ∈ part C (interval p)) :
      endpoint p x ∈ ⋃₀ F := by
    have inRow : endpoint p x ∈ row p := Set.mem_image_of_mem _ hx
    exact Set.mem_sUnion_of_mem inRow ⟨⟨p, rfl⟩, ⟨_, inRow⟩⟩
  refine ⟨F, rangeFinite.subset included, (Set.ncard_le_ncard included rangeFinite).trans count, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨p, rfl⟩ := hK.1
    obtain ⟨_, ⟨x, hx, _⟩⟩ := hK.2
    exact trimmed_row c.band _ (info p).1 (info p).2 ⟨time x, hx.2⟩ (localMap p)
  · ext a
    constructor
    · intro ha
      obtain ⟨K, hK, ha⟩ := Set.mem_sUnion.mp ha
      obtain ⟨⟨i, side⟩, rfl⟩ := hK.1
      obtain ⟨x, hx, rfl⟩ := ha
      cases side
      · obtain ⟨y, hy, j, hj, forward⟩ := next i hx
        exact ⟨other (C.row j y), Or.inl
          ⟨x, ((departure_iff i x).mp hx).1, i, i.isLt, y, hy, j, hj, forward, rfl, rfl⟩⟩
      · obtain ⟨y, hy, j, hj, forward⟩ := previous i hx
        exact ⟨C.row j y, Or.inr
          ⟨y, hy, j, hj, x, ((arrival_iff i x).mp hx).1, i, i.isLt, forward, rfl, rfl⟩⟩
    · rintro ⟨b, edge | edge⟩
      · obtain ⟨x, hx, i, hi, y, hy, j, hj, forward, rfl, _⟩ := edge
        exact membership (⟨i, hi⟩, false) (active ⟨i, hi⟩ ⟨j, hj⟩ hx hy forward).1
      · obtain ⟨x, hx, i, hi, y, hy, j, hj, forward, _, rfl⟩ := edge
        exact membership (⟨j, hj⟩, true) (active ⟨i, hi⟩ ⟨j, hj⟩ hx hy forward).2

  · intro K hK a ha b hb
    obtain ⟨⟨i,side⟩,rfl⟩ := hK.1
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    cases side
    · obtain ⟨t,ht,j,hj,f⟩ := next i hx
      obtain ⟨u,hu,k,hk,g⟩ := next i hy
      have eq : j = k := by
        rcases f with ⟨_,_,_⟩|⟨_,_,_⟩ <;> rcases g with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
      subst k
      have fixed := (c.maps j hj).fixed _ ht.1 _ hu.1
      exact ⟨other (C.row j t),other (C.row j u),
        .inl ⟨x,((departure_iff i x).mp hx).1,i,i.isLt,t,ht,j,hj,f,rfl,rfl⟩,
        .inl ⟨y,((departure_iff i y).mp hy).1,i,i.isLt,u,hu,j,hk,g,rfl,rfl⟩,
        fixed.1,congrArg Bool.not fixed.2⟩
    · obtain ⟨t,ht,j,hj,f⟩ := previous i hx
      obtain ⟨u,hu,k,hk,g⟩ := previous i hy
      have eq : j = k := by
        rcases f with ⟨_,_,_⟩|⟨_,_,_⟩ <;> rcases g with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
      subst k
      exact ⟨C.row j t,C.row j u,
        .inr ⟨t,ht,j,hj,x,((arrival_iff i x).mp hx).1,i,i.isLt,f,rfl,rfl⟩,
        .inr ⟨u,hu,j,hk,y,((arrival_iff i y).mp hy).1,i,i.isLt,g,rfl,rfl⟩,
        (c.maps j hj).fixed _ ht.1 _ hu.1⟩

theorem part_cost_of_local_rows {s : ℕ} {C : Cycle s} {W : Set ℝ}
    (c : LocalRows C) (order : W.OrdConnected) (sub : W ⊆ time '' C.base) :
    domainCost (edges C (part C W)) (2 * C.len) :=
  (part_arrival_of_local_rows c order sub).domainCost

variable {s : ℕ} {C : Cycle s} {V : Set ℝ} {cell : Fin s → Set ℝ}

theorem tile_arrival (rows : LocalRows C) (sub : V ⊆ time '' C.base)
    (p : Partition (C,V) cell) :
    arrivalCost (kept (C,V) cell) (s * (2 * C.len)) := by
  let Q := fun j => edges C (part C (cell j))
  have one (j : Fin s) (_ : j ∈ (Set.univ : Set (Fin s))) : arrivalCost (Q j) (2 * C.len) :=
    part_arrival_of_local_rows rows (p.2.1 j) ((p.1 j).trans sub)
  change arrivalCost (fun x y => ∃ j, Q j x y) _
  simpa only [Set.mem_univ,true_and,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin,
    Q] using arrival_union_le Set.finite_univ Q one

theorem tile_cost (rows : LocalRows C) (sub : V ⊆ time '' C.base)
    (p : Partition (C,V) cell) :
    domainCost (kept (C,V) cell) (s * (2 * C.len)) :=
  (tile_arrival rows sub p).domainCost

def clipped (C : Cycle s) (F : Finset (Set ℝ)) (T : Set ℝ → Fin s → Set ℝ) :
    Lax610153.Walks.System :=
  fun x y => ∃ V ∈ F, kept (C,V) (T V) x y

/-- The multiplication by the number of end intervals occurs after summing
all pieces of a single end. Degenerate and empty tiles are allowed. -/
theorem clipped_arrival {m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {a : RowChart m i L C} {u : Fin s} {F : Finset (Set ℝ)}
    {T : Set ℝ → Fin s → Set ℝ} (rows : LocalRows C)
    (split : CoreFringe C.h C.num s u (time '' C.base) F)
    (fit : ∀ V ∈ F, Border a V (T V)) :
    arrivalCost (clipped C F T) (2 * (s * (2 * C.len))) := by
  let Q := fun V => kept (C,V) (T V)
  have one (V : Set ℝ) (h : V ∈ (F : Set (Set ℝ))) :
      arrivalCost (Q V) (s * (2 * C.len)) := by
    refine tile_arrival rows ?_ (fit V h).1
    obtain ⟨_,_,_,eq⟩ := split.part _ h
    rw [eq]
    exact Set.inter_subset_left
  obtain ⟨G,fin,le,band,cover,arr⟩ := arrival_union_le F.finite_toSet Q one
  rw [Set.ncard_coe_finset] at le
  exact ⟨G,fin,le.trans (Nat.mul_le_mul_right _ split.size),band,cover,arr⟩

theorem clipped_cost {m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {a : RowChart m i L C} {u : Fin s} {F : Finset (Set ℝ)}
    {T : Set ℝ → Fin s → Set ℝ} (rows : LocalRows C)
    (split : CoreFringe C.h C.num s u (time '' C.base) F)
    (fit : ∀ V ∈ F, Border a V (T V)) :
    domainCost (clipped C F T) (2 * (s * (2 * C.len))) :=
  (clipped_arrival rows split fit).domainCost

end MISR.Integration.Destination.Native.Render
