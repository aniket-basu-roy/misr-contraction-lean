module
public import PartialStorage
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

variable {C : Cycle s} {u : Fin s} {F : Finset (Set ℝ)} {V : Set ℝ}
    (a : RowChart m i L C) (mt : Mount a.book)

/-- A coarse shift is used only for guarding and carving the middle out.
The native table of the source is never renumbered. -/
def Border (a : RowChart m i L C) (V : Set ℝ) (T : Fin s → Set ℝ) : Prop :=
  Partition (C,V) T ∧
  (∀ x y, piece (C,V) x y → (a.book.F (x,y) = false ∨ Authorized a.book (x,y)) →
      kept (C,V) T x y) ∧
  ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, kept (C,V) T e.1 e.2) → L.offer w

def Edges (C : Cycle s) (u : Fin s) (F : Finset (Set ℝ))
    (T : Set ℝ → Fin s → Set ℝ) (x y : Tick) :=
  guard (center u C) x y ∨ ∃ V ∈ F, kept (C,V) (T V) x y

def Uncut (C : Cycle s) (u : Fin s) (x y : Tick) :=
  ∃ z ∈ time '' C.base, edges C (part C (block C.h C.num s u z)) x y

variable (f : CoreFringe C.h C.num s u (time '' C.base) F)

include mt f in
theorem border (rows : LocalRows C) (hv : V ∈ F) : ∃ T, Border a V T := by
  have cv := f.convex _ hv
  obtain ⟨x,hx,out,eq⟩ := f.part _ hv
  have trunc : Truncated (C,V) :=
    ⟨cv,x,u,fun fix => out (core_fixed hx fix),by rw [show (C,V).2 = _ from eq]; exact Set.inter_subset_right⟩
  have sub : V ⊆ time '' C.base := by rw [eq]; exact Set.inter_subset_left
  obtain ⟨T,partn,_,save,_,lift⟩ := mt.subdivisionClip (a:=a) trunc rows ⟨cv,sub⟩
  exact ⟨T,partn,save,lift⟩

include f in
theorem cover (T : Set ℝ → Fin s → Set ℝ) (fit : ∀ V ∈ F, Border a V (T V))
    (h : Uncut C u x y) (ok : a.book.F (x,y) = false ∨ Authorized a.book (x,y)) :
    Edges C u F T x y := by
  obtain ⟨z,hz,e⟩ := h
  by_cases inside : z ∈ middle u C
  · refine .inl ⟨z,(times u).symm ▸ inside,?_⟩
    exact edges_weaken (fun _ g => ⟨⟨g.1,core_closed inside g.2⟩,g.2⟩) e
  obtain ⟨B,hb,zb⟩ := (f.cover z).mp ⟨hz,inside⟩
  refine .inr ⟨B,hb,(fit B hb).2.1 x y ?_ ok⟩
  rw [f.at_point hb zb]
  exact edges_weaken (fun t h => ⟨h.1,⟨t,h.1,rfl⟩,h.2⟩) e

end MISR.Integration.Destination.Native.Render
