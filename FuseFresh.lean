module
public import FusePrimitive
public import Fuse
public import PartialCover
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

namespace FreshPage
variable (p : FreshPage R U out v j) {e : Tick × Tick} {u : Fin (s k)}
    {F : Finset (Set ℝ)} {T : Set ℝ → Fin (s k) → Set ℝ}
    (cut : CoreFringe p.d.cycle.h p.d.cycle.num (s k) u (time '' p.d.cycle.base) F)
    (fit : ∀ V ∈ F, Border (p.d.chart p.native) V (T V))
    (live : (∃ t, ((out v.val).rows j).dom t) ∧ ((out v.val).rows j).cyclic = true)

theorem on_row (x : Tick) (h : occupies p.d.cycle p.d.cycle.base x) :
    (out v.val).touches j x := by
  obtain ⟨_,⟨t,ht,rfl⟩,a,ha,eq⟩ := h
  rw [p.d.at_start ht] at eq
  exact ⟨a,t,Nat.le_of_lt_succ ha,ht,eq⟩

noncomputable def build (cut : CoreFringe p.d.cycle.h p.d.cycle.num (s k) u
    (time '' p.d.cycle.base) F) (fit : ∀ V ∈ F, Border (p.d.chart p.native) V (T V))
    (live : (∃ t, ((out v.val).rows j).dom t) ∧ ((out v.val).rows j).cyclic = true) :
    Fragment (out v.val) ⟨j,live⟩ (m k) v.val (s k) where
  C := center u p.d.cycle
  length := rfl
  inside x hit := by
    obtain ⟨x',hx,a,ha,eq⟩ := hit
    exact p.on_row x ⟨x',hx.1,a,ha,eq⟩
  chart h := startCenter u (p.d.chart p.native) p.mount p.rows
    (by obtain ⟨x,hx⟩ := h; exact ⟨time x,hx.2⟩)
  available _ := center_available u (p.d.chart p.native) p.mount p.rows _
  P := clipped p.d.cycle F T
  touch x y edge := p.on_row x (clipped_away p.rows cut fit _ _ edge).1
  apart x y edge := (clipped_away p.rows cut fit _ _ edge).2
  reverse := clipped_reverse
  cost := clipped_arrival p.rows cut fit
  lift := clipped_lift p.rows cut fit

theorem keep (edge : Edges p.d.cycle u F T e.1 e.2)
    (ok : p.book.F e = false ∨ Authorized p.book e ∨ Reseal.Stationary (center u p.d.cycle) e) :
    (p.build cut fit live).good e := by
  rcases edge with g | pth
  · obtain ⟨z,⟨x,hx,eq⟩,a⟩ := g
    have h : (p.build cut fit live).C.base.Nonempty := ⟨x,hx⟩
    refine .inr ⟨h,⟨z,⟨x,hx,eq⟩,a⟩,?_⟩
    let c := (p.build cut fit live).chart h
    rcases ok with cold | auth | fixed
    · exact .inl ((c.tr.paint p.book.F e.1 e.2 e.1 e.2 rfl rfl).symm.trans cold)
    · exact .inr (.inl ⟨e,auth,rfl,rfl⟩)
    · exact .inr (.inr fixed)
  · exact .inl pth

theorem adjacency (t : ℝ) (ht : ((out v.val).rows j).dom t)
    (adj : ((out v.val).rows j).Adj t e.1 e.2) :
    (p.build cut fit live).good e := by
  obtain ⟨uncut,cold⟩ := p.uncut_adj u t ht _ _ adj
  exact p.keep cut fit live (cover (p.d.chart p.native) cut T fit uncut (.inl cold)) (.inl cold)

theorem saved (good : Reseal.Stationary (center u p.d.cycle) e ∨
    (Authorized p.book e ∧ Edges p.d.cycle u F T e.1 e.2)) :
    (p.build cut fit live).good e := by
  rcases good with stat | ⟨auth,edge⟩
  · exact p.keep cut fit live (.inl stat.guard_edge) (.inr (.inr stat))
  · exact p.keep cut fit live edge (.inr (.inl auth))
end FreshPage
end MISR.Integration.Destination.Native.Render
