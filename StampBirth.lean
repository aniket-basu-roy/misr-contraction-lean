module
public import StampChain
@[expose] public section

/-! Physical records on marked moving returns come from the installed
display. The allowed relation here is its exact image through the panel
changes. A separate clipping step can restrict that relation. -/
namespace MISR.Integration.Destination.Native.Stamp
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Birth

variable {m i : ℕ} {T : Physical} {D : Book m i T}

def permits (D : Book m i T) : Relation := fun x y => Authorized D (x,y)

theorem permits_orient (e : Pair) (r : Bool) :
    permits D (orient r e).1 (orient r e).2 ↔ Authorized D e := by
  cases r
  · exact Iff.rfl
  · exact ⟨fun h => Mount.reverseAuth (e:=e.swap) h,Mount.reverseAuth⟩

/-- Exact exclusion test at the current physical copies, in either
orientation, without converting the current coordinates to a local clock. -/
theorem PanelChain.authorized {B : Cell} {A Z : Source B} {R V : Ranges} {j : Rod}
    {fs : List Relation} {e : Pair} {σ : Stamps m} {w : Value m}
    (history : PanelChain j A R Z V fs) (a : ActualEdge A R j e)
    (start : Reads σ e w) (pos : 0 < w.1.size)
    (birth : Authorized D e ↔ Residue w ≠ i) :
    ∃ f, ActualEdge Z V j f ∧ Connected fs e f ∧ Reads (along σ fs) f w ∧
      (∀ r v, Charged (along σ fs) (orient r f) v ↔ Residue w = v) ∧
      (∀ r, move (permits D) fs (orient r f).1 (orient r f).2 ↔
        ¬ Charged (along σ fs) (orient r f) i) := by
  obtain ⟨f,⟨af,c⟩,_⟩ := history.physical a
  have read := c.read start
  refine ⟨f,af,c,read,read.charged_iff pos,fun r => ?_⟩
  rw [(c.orient r).move_iff,permits_orient,birth,read.charged_iff pos]
end MISR.Integration.Destination.Native.Stamp

namespace MISR.Walk.Overlay.Plan.Round
open MISR.Integration.Destination MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions
open Cyclic Marked Opened
open Birth Stamp

variable {m n : ℕ} {J : Type} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {B : Plan J ℝ m L} (R : Round B)
    (a : Label J m n) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : MISR.Walk.Marked.Complete ℝ)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res)
    (k : Fin m) (U : Displays B)

/-- Uniformly over all later geometric histories of any actual rod
with these pending endpoints, including a reversal of its orientation. -/
def PanelTest {T : MISR.Integration.Destination.Native.Physical} (D : Book m k.val T) : Prop :=
  ∀ (t : {t // (B.pending a.1).cell a.2 t}), t ∈ ts → Both (B:=B) a t.val →
    (B.pending a.1).coordinate j false t.val t.property ≠
      (B.pending a.1).coordinate j true t.val t.property →
    (¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
      ((B.pending a.1).coordinate j true t.val t.property)) → ∀ v : Bool,
    let H := B.pending a.1
    let e := (H.pair.tip v t.val,H.pair.tip (!v) t.val)
    let w := R.birthStamp U a e
    ∀ {C : Cell} {X Z : Source C} {Y V : Ranges} {rod : Rod} {fs : List Stamp.Relation},
      ActualEdge X Y rod e → PanelChain rod X Y Z V fs →
      ∃ f, ActualEdge Z V rod f ∧ Connected fs e f ∧ Reads (along (R.physicalStamp U) fs) f w ∧
        (∀ r i, Charged (along (R.physicalStamp U) fs) (orient r f) i ↔ Residue w = i) ∧
        (∀ r, move (permits D) fs (orient r f).1 (orient r f).2 ↔
          ¬ Charged (along (R.physicalStamp U) fs) (orient r f) k.val)

theorem panelTest {T : MISR.Integration.Destination.Native.Physical} {D : Book m k.val T}
    (h : R.MarkedTest a A c ts res k U D) : R.PanelTest a A c ts res k U D := by
  intro t mem both moves uncut v H e w C X Z Y V rod fs actual history
  obtain ⟨hw,pos,iff⟩ := h t mem both moves uncut v
  refine history.authorized actual ?_ pos iff
  intro r
  cases r
  · exact hw
  · exact (R.physicalStamp_swap U e).trans hw

theorem packed_panel_test (disp : U a = .moving A c ts res eq)
    {M : ℕ} (out : ℕ → Space M R.next) (h : R.Packed (R.table U) out)
    (hk : (B.pending a.1).InternalAt a.2 k) (keep : R.omitIndex a ≠ k)
    (live : ∃ x, (B.batch a).reserve false x) :
    ∃ s : Fin M, (out k.val).rows s = R.primitive k a ∧
      (out k.val).cyclicWords s = R.table U k a ∧
      ∃ D : Book m k.val ((out k.val).rows s),
        D.Native (out k.val) s ∧ D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧
        R.Born U D ∧ Nonempty (Mount D) ∧ R.PanelTest a A c ts res k U D := by
  obtain ⟨s,rows,words,D,native,turn,flag,narrow,born,mount,test⟩ :=
    R.packed_authorization a A c ts res eq k U disp out h hk keep live
  exact ⟨s,rows,words,D,native,turn,flag,narrow,born,mount,R.panelTest a A c ts res k U test⟩

end MISR.Walk.Overlay.Plan.Round
