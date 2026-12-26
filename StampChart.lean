module
public import StampBirth
public import ResChart
@[expose] public section

/-! Read the inherited birth family and boundary number directly from
the chart of the current intact cycle. No declaration about the chart's
current stamps is required. -/
namespace MISR.Integration.Destination.Native.Stamp
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Birth

def graph (T : Change) : Relation := fun x y => T.send x = some y

theorem geometry {B : Cell} {X Z : Source B} {Y V : Ranges} {rod : Rod} {fs : List Change}
    (h : Survives rod X Y Z V fs) : PanelChain rod X Y Z V (fs.map graph) := by
  induction h with
  | start => exact .start
  | step _ geo keep marks ok bd ih =>
    have eq : graph (fromChange bd) = _ := funext fun x => funext fun y =>
      propext (change_iff bd x y)
    rw [List.map_cons,eq]
    exact .step ih geo keep marks ok bd

theorem connected {fs : List Change} {e f : Pair} (h : CarriesEdge fs e f) :
    Connected (fs.map graph) e f := by
  induction h with
  | start => exact .refl
  | @step F fs e f g _ sent ih =>
    exact .step ih ⟨fun _ _ _ a b => Option.some.inj (a.symm.trans b),
      fun _ _ _ a b => F.inj _ _ _ a b⟩ sent

theorem actualSent {B : Cell} {X Z : Source B} {Y V : Ranges} {rod : Rod} {fs : List Change}
    {e f : Pair} (history : Survives rod X Y Z V fs)
    (a : ActualEdge X Y rod e) (b : ActualEdge Z V rod f) (r : Bool) :
    Sent (Reseal.chain fs).send (orient r e) (orient r f) := by
  obtain ⟨g,ag,h⟩ := history.carries a
  rw [ag.unique b] at h
  cases r
  · exact Reseal.physical.mpr h
  · exact Reseal.physical.mpr h.swap

end MISR.Integration.Destination.Native.Stamp

namespace MISR.Integration.Destination.Native.Reseal.Chart
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.CyclicStrip
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Birth Stamp

variable {m i s : ℕ} {C : Cycle s} (c : Chart m i C) {e f : Pair}
  {B : Cell} {X Z : Source B} {Y V : Ranges} {rod : Rod}

theorem panel_authorized (history : Survives rod X Y Z V c.steps)
    (a : ActualEdge X Y rod e) (b : ActualEdge Z V rod f) (r : Bool) :
    c.authorized (orient r f) ↔ Authorized c.row.book e :=
  (c.authorized_iff (actualSent history a b r)).trans (permits_orient e r)

theorem panel_marked (history : Survives rod X Y Z V c.steps)
    (a : ActualEdge X Y rod e) (b : ActualEdge Z V rod f) {σ : Stamps m}
    {P : Versions m} (start : Stamp.Reads σ e (P,c.sys.label e)) (pos : 0 < P.size)
    (r : Bool) :
    c.boundary (orient r f) = c.sys.label e ∧
    through σ c.steps (orient r f) = some (P,c.boundary (orient r f)) ∧
    (∀ j, Charged (through σ c.steps) (orient r f) j ↔
      P.atIdx (c.boundary (orient r f) % P.size) = j) := by
  have plain := actualSent history a b false
  have eq : c.boundary f = c.sys.label e :=
    c.sys.post_label c.tr.inj (e:=e) (f:=f) plain.1 plain.2
  have facing : c.boundary (orient r f) = c.sys.label e := by
    cases r
    · exact eq
    · exact (max_comm (c.ordinal f.2) (c.ordinal f.1)).trans eq
  have read : Stamp.Reads (through σ c.steps) f (P,c.sys.label e) :=
    fun u => ((physical.mp (actualSent history a b u)).read σ).trans (start u)
  rw [facing]
  exact ⟨rfl,read r,read.charged_iff pos r⟩

theorem panel_residue (history : Survives rod X Y Z V c.steps)
    (a : ActualEdge X Y rod e) (b : ActualEdge Z V rod f) {σ : Stamps m}
    {P : Versions m} (start : Stamp.Reads σ e (P,c.sys.label e)) (pos : 0 < P.size)
    (test : Authorized c.row.book e ↔ P.atIdx (c.sys.label e % P.size) ≠ i)
    (r : Bool) :
    c.authorized (orient r f) ↔ ¬ Charged (through σ c.steps) (orient r f) i := by
  obtain ⟨eq,_,read⟩ := c.panel_marked history a b start pos r
  rw [c.panel_authorized history a b,test,read,eq]

end MISR.Integration.Destination.Native.Reseal.Chart
