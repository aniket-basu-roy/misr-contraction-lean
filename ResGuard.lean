module
public import ResStore
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Predecessor Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone)
open Birth (Change Stamps CarriesEdge)
open Lax610153.Returns

variable {k i n : ℕ} {mate : Tick → Option Tick} {Y : Space n mate}
    {C : Cycle (s k)} {c : Chart (m k) i C} {x y : Tick}

/-- Necessary condition for the original guarded slot to support a literal
native row chart. No extra hypothesis about the frontier of the base. -/
theorem Stored.guard_required (slot : Stored c Y) (a : RowChart (m k) i Y C)
    (hx : x ∈ C.base) (hy : y ∈ C.base) (step : time y = C.h (time x)) :
    guard C (C.row (C.len - 1) x) (other (C.row 0 y)) := by
  obtain ⟨j,_,_,_,touch,tab⟩ := slot
  have len := a.len
  obtain ⟨l,t,located⟩ := (touch (C.row 0 x)).mpr ⟨x,hx,0,by omega,rfl⟩
  have uniq : j = a.slot := (Y.row_unique located
    (i:=l) (k:=0) (w:=a.coord x)
    ⟨Nat.zero_le _,a.live x hx,by rw [a.row x hx 0 (by omega)]; rfl⟩).1
  subst j
  let e := (C.row (Y.rows a.slot).d x,other (C.row 0 y))
  have both : ∀ f ∈ [e], Y.touches a.slot f.1 ∧ Y.touches a.slot f.2 := by
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact ⟨(touch _).mpr ⟨x,hx,_,by omega,rfl⟩,(touch _).mpr ⟨y,hy,0,by omega,rfl⟩⟩
  have legal : a.book.legal [e] := by
    refine ⟨trivial,fun f hf => ?_,.inl ?_⟩
    · rw [List.mem_singleton.mp hf]
      exact .inr (a.turn x hx y hy step)
    · simp only [hits]
      split <;> decide
  have raw := (a.stored.2 [e] both).mpr legal
  rw [tab] at raw
  rw [← len, Nat.add_sub_cancel]
  exact raw.1.2 e (by simp)

end MISR.Integration.Destination.Native.Reseal
