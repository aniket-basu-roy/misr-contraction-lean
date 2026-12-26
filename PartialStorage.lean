module
public import PartialSource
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

variable {C : Cycle s} (u : Fin s)

def middle (C : Cycle s) := core C.h C.num s u (time '' C.base)

def center (C : Cycle s) : Cycle s :=
  { C with shift := u, base := part C (middle u C) }

theorem times : time '' (center u C).base = middle u C := by
  ext x
  constructor
  · rintro ⟨a,g,rfl⟩
    exact g.2
  · intro h
    obtain ⟨a,ha,rfl⟩ := core_subset h
    exact ⟨a,⟨ha,h⟩,rfl⟩

theorem closed_center (rows : LocalRows C) (non : (middle u C).Nonempty) :
    Regular (center u C) := by
  have cv := core_interval rows.numbering u (time_band rows.band)
  refine ⟨⟨?_,fun x hx y hy => rows.band.fixed x hx.1 y hy.1,?_⟩,rows.positive,?_,
    fun i hi j hj x hx y hy => rows.unique i hi j hj x hx.1 y hy.1,rows.numbering,?_⟩
  · have pos : (time '' (center u C).base).Nonempty := (times u).symm ▸ non
    exact pos.of_image
  · exact fun x hx y hy z eq l r =>
      ⟨rows.band.between _ hx.1 _ hy.1 z eq l r,cv.out hx.2 hy.2 ⟨l,r⟩⟩
  · intro j hj
    have maps := rows.maps j hj
    obtain ⟨f,c,read⟩ := maps.read
    exact ⟨fun x hx y hy => maps.fixed x hx.1 y hy.1,f,c,fun x hx => read x hx.1⟩
  · rw [times]
    exact fun _ hz => core_closed hz

def readCenter (a : RowChart m i L C) : RowChart m i L (center u C) where
  slot := a.slot
  book := a.book
  stored := a.stored
  coord := a.coord
  len := a.len
  live x hx := a.live x hx.1
  row x hx := a.row x hx.1
  turn x hx y hy := a.turn x hx.1 y hy.1

def startCenter (a : RowChart m i L C) (mt : Mount a.book) (rows : LocalRows C)
    (non : (middle u C).Nonempty) : Reseal.Chart m i (center u C) :=
  Reseal.Chart.initial (readCenter u a) mt (closed_center u rows non)

theorem center_available (a : RowChart m i L C) (mt : Mount a.book) (rows : LocalRows C)
    (non : (middle u C).Nonempty) : (startCenter u a mt rows non).Available L :=
  Reseal.Chart.initialAvailable _ _ _

end MISR.Integration.Destination.Native.Render
