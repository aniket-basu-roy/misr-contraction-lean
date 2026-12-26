module
public import CarveSlot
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
open Reseal Stamp Birth Lax610153.Definitions Lax610153.Extensions
variable (p : FreshPage R U out v j) {u : Fin (s k)} {fs : List Change} {C : Cycle (s k)}
    (h : History (center u p.d.cycle) fs C)

/-- The saved center at the end of an arbitrary finite history inherits
the original reading on the actual newly installed slot. -/
noncomputable def descendant : Reseal.Chart (m k) v.val C where
  count := n
  matching := R.next
  layer := out v.val
  root := center u p.d.cycle
  row := readCenter u (p.d.chart p.native)
  mount := p.mount
  steps := fs
  history := h

theorem endpoints {x : Tick} (hx : x ∈ C.base) (q : Mount.Phase p.book) (r : Bool)
    {d : ℕ} (hd : d < p.book.system.width q.b)
    (addr : p.mount.addr q.b ((p.book.system.grid q.b).z d) = recover ((out v.val).rows j) x) :
    let c := p.descendant h
    let y := Reseal.Chart.tip (C:=C) r x
    c.Decode y q.b (legAt (p.mount.side q.b) r) d ((p.book.system.grid q.b).z 0) ∧
      c.ordinal y = d :=
  (p.descendant h).exact_boundary hx q r hd addr

theorem seeds {x : Tick} (hx : x ∈ C.base) (q : Mount.Phase p.book) (r : Bool)
    {d : ℕ} {z : ℝ} (hd : d < p.book.system.width q.b) (hz : (p.book.system.grid q.b).Own d z)
    (addr : p.mount.addr q.b z = recover ((out v.val).rows j) x) :
    let c := p.descendant h
    let y := Reseal.Chart.tip (C:=C) r x
    let side := legAt (p.mount.side q.b) r
    c.delivered q.b side z = some y ∧ c.ordinal y = d ∧
    ∃! w, c.Decode y q.b side d w ∧ (p.book.system.grid q.b).orbit w d = z :=
  (p.descendant h).recover hx q r hd hz addr

theorem residue {t : {t // (P.pending p.a.1).cell p.a.2 t}}
    (mem : t ∈ p.reading.marks) (both : Both (B:=P) p.a t.val)
    (moves : (P.pending p.a.1).coordinate p.reading.index false t.val t.property ≠
      (P.pending p.a.1).coordinate p.reading.index true t.val t.property)
    (uncut : ¬ p.reading.atlas.Cut p.reading.order p.reading.marks p.reading.res
      ((P.pending p.a.1).coordinate p.reading.index false t.val t.property)
      ((P.pending p.a.1).coordinate p.reading.index true t.val t.property)) (o : Bool) :
    let c := p.descendant h
    let H := P.pending p.a.1
    let e := (H.pair.tip o t.val,H.pair.tip (!o) t.val)
    let w := R.birthStamp U p.a e
    ∀ {D : Cell} {X Z : Source D} {Y V : Ranges} {rod : Rod},
      ActualEdge X Y rod e → Survives rod X Y Z V fs →
      ∀ {σ τ : Stamps (m k)} {final : Tick → Option Tick},
      Birth.Trace rod (m k) X Y R.next (update R U σ) Z V final τ →
      ∃ f, ActualEdge Z V rod f ∧ final f.1 = some f.2 ∧ final f.2 = some f.1 ∧
        Stamp.Reads τ f w ∧ 0 < w.1.size ∧
        ∀ r, (∀ b, (c.sys.family b,c.boundary (orient r f)) = w) ∧
        (∀ i, Charged τ (orient r f) i ↔ Residue w = i) ∧
        (c.authorized (orient r f) ↔ ¬ Charged τ (orient r f) v.val) :=
  R.marked_mixed p.a p.reading.atlas p.reading.order p.reading.marks p.reading.res
    v U (p.descendant h) p.born p.graph p.reading.test mem both moves uncut o

end FreshPage

end MISR.Integration.Destination.Native.Render
