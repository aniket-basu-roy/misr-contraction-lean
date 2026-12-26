module
public import RealPLNormalize
@[expose] public section

/-! Normalization preserves the geometric destination certificate,
including the matching, intact cycle tables, lifts and size estimates. -/
namespace MISR.Integration.RealPL
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip
open Lax610153.Versions (Record)
open Lax610153.Subdivision Lax610153.Transfer
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Destination.Native.Reseal

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k n q b : ℕ} {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {mate : Tick → Option Tick} {L : ℕ → Space n mate}

theorem allOffers (L : ℕ → Space n mate) : oldOffers (fun i => layer (L i)) = oldOffers L :=
  funext fun i => funext fun w => propext (offer (L i) w)

theorem full {i : ℕ} {C : Cycle (s k)} {c : Chart (m k) i C} {Y : Space n mate}
    (before : FullSlot c Y) : FullSlot c (layer Y) := by
  obtain ⟨j,flag,used,d,touch,words⟩ := before
  exact ⟨j,flag,(live Y j).mpr used,d,fun x => (touches Y j x).trans (touch x),words⟩

theorem realized {v : Fin (m k)} {M : Family (s k)} {charts : Atlas (m k) v.val M}
    {Y : Space (capacity k q b) (priorMate r (change G J r.R u.R))}
    {bd : Bounded G H J K r.R u.R}
    (out : Realized bd v L M charts q b Y) : Realized bd v L M charts q b (layer Y) := by
  have cv (x : Tick) := (covered Y x.1).trans (out.cover x)
  refine ⟨cv,uniqueRows _ cv,fun w h => out.lift _ ((offer Y w).mp h),
    (size Y).trans_le out.count,(rows Y).trans_le out.rowsBound,?_⟩
  obtain ⟨D,Z,div,cla,fit,away,single,sub,W,til,sz,ready,cap,store,atlas,old,slots⟩ := out.source
  exact ⟨D,Z,div,cla,fit,fun x h => (pathOnly Y x.1).mpr (away x h),
    fun x y => (offer Y _).trans (single x y),fun x y => (sub x y).trans
      (and_congr (primitive Y x y).symm (pathOnly Y x.1).symm),
    W,til,sz,ready,cap,fun p hp h => full (store p hp h),atlas,
    fun C hc w ok => (offer Y w).mpr (old C hc w ok),fun C hc => full (slots C hc)⟩

end MISR.Integration.RealPL
