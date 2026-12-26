module
public import CarveSlot
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Predecessor Lax610153Proofs Lax610153.Schedules
open Lax610153.Versions (Record)
open Lax610153.Bands Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round MISR.Integration.RealPL
open MISR.Integration.Election
open scoped Classical

variable {B : Cell} {A : Source B} {k n l : ℕ} {J : Type}
    {r : Record A (m k) (s k)} {old : Tick → Option Tick}
    {G : ℕ → Space l old} {P : Plan J ℝ (m k) G}
    {R : Round P} {U : Displays P} {out : ℕ → Space n R.next}
    {v : Fin (m k)} {j : Fin n} {ι : Type}

abbrev Pages (R : Round P) (U : Displays P) (out : ℕ → Space n R.next) :=
  ∀ a : Slots R U out, FreshPage R U out a.val.1 a.val.2

variable [Fintype ι] (b : Pages R U out) (q : ι → Prop) (e : ι → Tick × Tick)

def Eligible (j : Slots R U out) (i : ι) :=
  q i ∧ (b j).book.turn (e i) ∧ Authorized (b j).book (e i)

omit [Fintype ι] in
theorem at_most_one {a c : Slots R U out} {i : ι}
    (p : Eligible b q e a i) (t : Eligible b q e c i) (same : a.val.1 = c.val.1) :
    a = c := by
  obtain ⟨⟨v,j⟩,ha⟩ := a
  obtain ⟨⟨w,l⟩,hc⟩ := c
  change v = w at same
  subst w
  obtain ⟨_,_,x⟩ := (b ⟨(v,j),ha⟩).touch p.2.1
  obtain ⟨_,_,y⟩ := (b ⟨(v,l),hc⟩).touch t.2.1
  have jl : j = l := ((out v.val).row_unique x y).1
  subst l
  rfl

noncomputable def fromPages : Trims k (Slots R U out) ι where
  owner j := j.val.1
  hits j := Finset.univ.filter (Eligible b q e j)
  atTime j i := Classical.choose ((b j).clock (e i))
  C j := (b j).d.cycle
  width _ := n
  mate _ := R.next
  L j := out j.val.1.val
  a j := (b j).d.chart (b j).native
  mounts j := (b j).mount
  rows j := (b j).rows
  unique _ _ _ hi hj same :=
    at_most_one b q e (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 same

theorem uniform (pos : 0 < m k) :
    let H := fromPages b q e
    ∃ u : Slots R U out → Fin (s k), ∃ F : Slots R U out → Finset (Set ℝ),
      ∃ T : Slots R U out → Set ℝ → Fin (s k) → Set ℝ,
      m k * (∑ v, tally (H.lost u v)) ≤ tally q ∧
      (∑ j, ∑ W ∈ F j, {A | (∃ r, T j W r = A) ∧ A.Nonempty}.ncard) ≤
        2*s k*Fintype.card (Slots R U out) ∧
      ∀ j, CoreFringe (H.C j).h (H.C j).num (s k) (u j) (time '' (H.C j).base) (F j) ∧
      (∀ live : (middle (u j) (H.C j)).Nonempty, Regular (center (u j) (H.C j)) ∧
        (startCenter (u j) (H.a j) (H.mounts j) (H.rows j) live).Available (H.L j)) ∧
      (∀ W ∈ F j, Border (H.a j) W (T j W)) ∧
      ∀ i, Eligible b q e j i → ¬ H.lost u j.val.1 i →
        Edges (H.C j) (u j) (F j) (T j) (e i).1 (e i).2 := by
  intro H
  have sub (j : Slots R U out) (i : ι) (h : i ∈ H.hits j) : q i :=
    (show Eligible b q e j i from (Finset.mem_filter.mp h).2).1
  obtain ⟨u,F,T,charge,count,ok⟩ := H.simultaneous pos q sub
  refine ⟨u,F,T,charge,count,fun j => ⟨(ok j).1,(ok j).2.1,(ok j).2.2.1,?_⟩⟩
  intro i hit keep
  apply (ok j).2.2.2 _ _ _ (.inr hit.2.2)
  apply Classical.choose_spec ((b j).clock (e i)) hit.2.1 (u j)
  exact Classical.byContradiction fun g =>
    keep ⟨j,rfl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,g⟩

end MISR.Integration.Destination.Native.Render
