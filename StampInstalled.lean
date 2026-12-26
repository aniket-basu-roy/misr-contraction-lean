module
public import StampChart
@[expose] public section

/-! The two birth facts used below are outputs of packed_authorization.
Neither current chart labels nor the identity of a charged version are
assumed. The family and number are compared for every root block. -/
namespace MISR.Walk.Overlay.Plan.Round
open MISR.Integration.Destination MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.CyclicStrip
open Cyclic Marked Opened
open Birth Stamp

variable {m n s : ℕ} {J : Type} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {B : Plan J ℝ m L} (R : Round B)
    (a : Label J m n) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : MISR.Walk.Marked.Complete ℝ)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res k : Fin m)
    (U : Displays B) {C : Cycle s} (d : Reseal.Chart m k.val C)
    {t : {t // (B.pending a.1).cell a.2 t}}

theorem marked_chart
    (born : R.Born U d.row.book) (turn : d.row.book.turn = ReturnAt B a)
    (test : R.MarkedTest a A c ts res k U d.row.book)
    (mem : t ∈ ts) (both : Both (B:=B) a t.val)
    (moves : (B.pending a.1).coordinate j false t.val t.property ≠
      (B.pending a.1).coordinate j true t.val t.property)
    (uncut : ¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
      ((B.pending a.1).coordinate j true t.val t.property)) (v : Bool) :
    let H := B.pending a.1
    let e := (H.pair.tip v t.val,H.pair.tip (!v) t.val)
    let w := R.birthStamp U a e
    ∀ {D : Cell} {X Z : Source D} {Y V : Ranges} {rod : Rod},
      ActualEdge X Y rod e → Survives rod X Y Z V d.steps →
      ∃ f, ActualEdge Z V rod f ∧
        Stamp.Reads (through (R.physicalStamp U) d.steps) f w ∧ 0 < w.1.size ∧
        ∀ r, (∀ b, (d.sys.family b,d.boundary (orient r f)) = w) ∧
        (∀ i, Charged (through (R.physicalStamp U) d.steps) (orient r f) i ↔ Residue w = i) ∧
        (d.authorized (orient r f) ↔ ¬ Charged (through (R.physicalStamp U) d.steps)
          (orient r f) k.val) := by
  intro H e w D X Z Y V rod actual history
  obtain ⟨hw,pos,iff⟩ := test t mem both moves uncut v
  obtain ⟨f,af,_⟩ := history.carries actual
  have read : Stamp.Reads (through (R.physicalStamp U) d.steps) f w := by
    intro r
    rw [(Reseal.physical.mp (actualSent history actual af r)).read]
    cases r
    · exact hw
    · exact (R.physicalStamp_swap U e).trans hw
  refine ⟨f,af,read,pos,fun r => ⟨?_,read.charged_iff pos r,?_⟩⟩
  · intro b
    have he : d.row.book.turn e := by
      rw [turn]
      exact ⟨t.val,v,both,rfl,rfl⟩
    have old : (d.sys.family b,d.sys.label e) = w :=
      Option.some.inj ((born e he b).symm.trans hw)
    have sent := actualSent history actual af r
    have num : d.boundary (orient r f) = d.sys.label (orient r e) :=
      d.sys.post_label d.tr.inj (e:=orient r e) (f:=orient r f) sent.1 sent.2
    rw [num]
    cases r
    · exact old
    · rw [← old]
      exact Prod.ext rfl (max_comm (d.sys.owner e.2) (d.sys.owner e.1))
  · rw [d.panel_authorized history actual af,read.charged_iff pos]
    exact iff

end MISR.Walk.Overlay.Plan.Round
