module
public import ExtraTrBirth
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Predecessor Lax610153Proofs Lax610153.Schedules
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round
open scoped Classical

variable {B : Cell} {A : Source B} {m s n l : ℕ} {J : Type}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {i : ℕ} {S : Physical} {D : Book m i S}
    {old : Tick → Option Tick} {G : ℕ → Space l old} {P : Plan J ℝ m G}
    {a : Label J m l} {k : Fin m}

open Lax610153.Bands Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153.Returns MISR.Integration.RealPL

theorem BeforeTrim.Exact.uncut_rev {d : BeforeTrim s D} (g : d.Exact) (u : Fin s)
    {x y : ℝ} (hx : S.dom x) (hy : S.dom y)
    (e : D.turn (S.tip true x,S.tip false y))
    (same : d.h (S.level 0 x) ∈ block d.h d.num s u (S.level 0 x)) :
    Uncut d.cycle u (S.tip false y) (S.tip true x) := by
  obtain ⟨z,hz,h⟩ := g.uncut u hx hy e same
  exact ⟨z,hz,Or.symm h⟩

/-- Count missing authorized turns in the output itself. An occurrence can
be oriented either way and many occurrences can share one address. -/
theorem BeforeTrim.Exact.carve_loss {ι : Type} {D : Book m i (L.rows j)}
    {d : BeforeTrim s D} (g : d.Exact) (stored : D.Native L j)
    (mt : Mount D) (rows : LocalRows d.cycle) (V : Finset ι)
    (e : ι → Tick × Tick) (auth : ∀ a ∈ V, D.turn (e a) ∧ Authorized D (e a))
    (oriented : ∀ a ∈ V, ∃ x y, (L.rows j).dom x ∧ (L.rows j).dom y ∧
      (e a = ((L.rows j).tip true x,(L.rows j).tip false y) ∨
       e a = ((L.rows j).tip false y,(L.rows j).tip true x))) :
    ∃ u : Fin s, ∃ F : Finset (Set ℝ), ∃ T : Set ℝ → Fin s → Set ℝ,
      CoreFringe d.h d.num s u (time '' d.cycle.base) F ∧
      s * (V.filter (fun a => ¬ Edges d.cycle u F T (e a).1 (e a).2)).card ≤ V.card ∧
      (∀ live : (middle u d.cycle).Nonempty, Regular (center u d.cycle) ∧
        (startCenter u (d.chart stored) mt rows live).Available L) ∧
      (∀ W ∈ F, Border (d.chart stored) W (T W)) ∧
      (∑ W ∈ F, {J | (∃ j, T W j = J) ∧ J.Nonempty}.ncard) ≤ 2*s ∧
      ∀ x y, Uncut d.cycle u x y → (D.F (x,y) = false ∨ Authorized D (x,y)) →
        Edges d.cycle u F T x y := by
  choose! x y good using oriented
  let atTime (a) := (L.rows j).level 0 (x a)
  obtain ⟨u,F,T,f,le,live,border,size,save⟩ := carve (d.chart stored) mt rows V atTime
  refine ⟨u,F,T,f,le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) le,
    live,border,size,save⟩
  intro a h
  obtain ⟨mem,miss⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨mem,fun same => miss (save _ _ ?_ (.inr (auth a mem).2))⟩
  have turn := (auth a mem).1
  obtain ⟨hx,hy,eq|eq⟩ := good a mem
  · rw [eq] at turn ⊢
    exact g.uncut u hx hy turn same
  · rw [eq] at turn ⊢
    exact g.uncut_rev u hx hy (D.unturn _ turn) same

end MISR.Integration.Destination.Native.Render
