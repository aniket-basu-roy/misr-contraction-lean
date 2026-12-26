module
public import StampInstalled
@[expose] public section

/-! A chart can follow its own intact history while the physical matching
undergoes additional rebuilds. The intermediate matching need not be
copied into the chart. Agreement follows from the actual rod's unique
endpoints in the common final panel. -/
namespace MISR.Integration.Destination.Native.Stamp
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions
open Birth

theorem project {m : ℕ} {D : Cell} {X Z : Source D} {Y V : Ranges} {rod : Rod}
    {initial final : Tick → Option Tick} {σ τ : Stamps m}
    (h : Birth.Trace rod m X Y initial σ Z V final τ) :
    ∃ fs, Survives rod X Y Z V fs := by
  induction h with
  | start => exact ⟨[],.start⟩
  | rebuild _ _ _ _ ih => exact ih
  | panel _ geo keep marks ok bd _ ih =>
    obtain ⟨fs,old⟩ := ih
    exact ⟨fromChange bd::fs,.step old geo keep marks ok bd⟩
end MISR.Integration.Destination.Native.Stamp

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

theorem marked_mixed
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
      ∀ {σ τ : Stamps m} {final : Tick → Option Tick},
      Birth.Trace rod m X Y R.next (update R U σ) Z V final τ →
      ∃ f, ActualEdge Z V rod f ∧ final f.1 = some f.2 ∧ final f.2 = some f.1 ∧
        Stamp.Reads τ f w ∧ 0 < w.1.size ∧
        ∀ r, (∀ b, (d.sys.family b,d.boundary (orient r f)) = w) ∧
        (∀ i, Charged τ (orient r f) i ↔ Residue w = i) ∧
        (d.authorized (orient r f) ↔ ¬ Charged τ (orient r f) k.val) := by
  intro H e w D X Z Y V rod actual history σ τ final mixed
  obtain ⟨f,af,_,pos,tests⟩ :=
    R.marked_chart a A c ts res k U d born turn test mem both moves uncut v actual history
  have ret : ReturnAt B a e := ⟨t.val,v,both,rfl,rfl⟩
  obtain ⟨g,ag,x,y,l,r⟩ := mixed.read actual (new_pair R ret) (new_pair R (birth_reverse ret))
  have eq := ag.unique af
  subst g
  have read : Stamp.Reads τ f w := by
    intro u
    have issued : update R U σ e = some w := by rw [update,R.physicalStamp_return U ret]
    cases u
    · exact l.trans issued
    · have flip : update R U σ e.swap = some w := by
        rw [update,R.physicalStamp_swap,R.physicalStamp_return U ret]
      exact r.trans flip
  refine ⟨f,af,x,y,read,pos,fun o => ⟨(tests o).1,read.charged_iff pos o,?_⟩⟩
  rw [(tests o).2.2,(tests o).2.1,read.charged_iff pos]

end MISR.Walk.Overlay.Plan.Round
