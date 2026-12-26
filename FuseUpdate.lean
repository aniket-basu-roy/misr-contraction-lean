module
public import IterateStep
public import FusePack
public import FuseNorm
public import CarveAll
public import Fuse
@[expose] public section
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Bands (states)
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic
open Destination (Space)
open Destination.Native.Reseal Destination.Native.Render Election
open scoped Classical
open Destination.Native (Authorized)

/-- Each output slot carries its own fragment. -/
theorem update (k : ℕ) : UpdateRule k := by
  intro B A r ι inst Y a d π z out pk b u Q T fits f
  let R := Y.round a d π
  let U := Y.F.displays completeReal a
  let need (j : Destination.Native.Render.Slots R U out) (e : Tick × Tick) :=
    Stationary (center (u j) (b j).d.cycle) e ∨ (Authorized (b j).book e ∧
      Edges (b j).d.cycle (u j) (Q j) (T j) e.1 e.2)
  have each (v : Fin (m k)) :
      ∃ g : Pieces (Norm.layer (out v.val)) (m k) v.val (s k),
        ∀ e, Kept (Y.L v.val) (f v) e ∨ Y.Gains a d π out b u Q T v e →
        Kept (Norm.layer (out v.val)) g e := by
    have cyc (j : Destination.Native.Render.Slots R U out) :
        ((out j.val.1.val).rows j.val.2).cyclic = true := (b j).native.1
    have built := weave (v:=v) pk (f v) need cyc
    have slots : ∀ c : Loop (out v.val), ∀ h : NewSlot R U out v c.val,
        ∃ g : Fragment (out v.val) c (m k) v.val (s k),
          (∀ t, ((out v.val).rows c.val).dom t → ∀ e : Tick × Tick,
            ((out v.val).rows c.val).Adj t e.1 e.2 → g.good e) ∧
          ∀ e, need ⟨(v,c.val),h⟩ e → g.good e := by
      intro c h
      let j : Destination.Native.Render.Slots R U out := ⟨(v,c.val),h⟩
      have cut := (fits j).1
      have fit := (fits j).2.2.1
      exact ⟨(b j).build cut fit c.property, fun t ht _ adj =>
        (b j).adjacency cut fit c.property t ht adj,
        fun _ ok => (b j).saved cut fit c.property ok⟩
    obtain ⟨p,ok⟩ := built slots
    obtain ⟨g,save⟩ := normalized (v:=v) p
    refine ⟨g,fun e sent => save e (ok e ?_)⟩
    rcases sent with old | bridge | ⟨j,eq,_,good⟩
    · exact .inl old
    · exact .inr (.inl bridge)
    · exact .inr (.inr ⟨j,eq,good⟩)
  choose g proof using each
  exact ⟨g,proof⟩
end MISR.Integration.Iteration
