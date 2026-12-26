module
public import ResChart
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Predecessor Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone)
open Birth (Change Stamps CarriesEdge)
variable {s m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {A C : Cycle s} {T U : Change} {F : Lax610153.Walks.System}
    {X W : Set ℝ} {fs : List Change} {x y : Tick} {e f : Tick × Tick}
    {u v w : Word Tick}

namespace Chart
variable (c : Chart m i C)

def tip {C : Cycle s} (r : Bool) (x : Tick) : Tick :=
  if r then C.row (C.len-1) x else other (C.row 0 x)

theorem pins (hx : x ∈ C.base) (r : Bool) :
    c.tr.send ((c.layer.rows c.row.slot).tip r (c.row.coord x)) = some (tip (C:=C) r x) := by
  have len : C.len = (c.layer.rows c.row.slot).d + 1 := c.trace.len.trans c.row.len.symm
  cases r with
  | false =>
    rw [Mount.leftTip (a:=c.row) (p:=(c.root,Set.univ)) (c.trace.sub hx)]
    exact (c.trace.ports 0 c.trace.valid.positive x hx).2
  | true =>
    rw [Mount.rightTip (a:=c.row) (p:=(c.root,Set.univ)) (c.trace.sub hx)]
    simp only [tip, if_true, len, Nat.add_sub_cancel]
    exact (c.trace.ports _ (by omega) x hx).1

/-- Decode only on the support of a surviving physical copy. -/
def Decode (y : Tick) (b : c.row.book.K) (r : Bool) (d : ℕ) (u : ℝ) :=
  d < c.sys.width b ∧ (c.sys.grid b).Own 0 u ∧
    c.delivered b r ((c.sys.grid b).orbit u d) = some y

theorem decode_unique {b b' : c.row.book.K} {r r' : Bool} {d d' : ℕ} {u u' : ℝ}
    (a : c.Decode y b r d u) (a' : c.Decode y b' r' d' u') :
    b = b' ∧ r = r' ∧ d = d' ∧ u = u' := by
  have g := (c.sys.grid b).orbit_own a.2.1 d
  have g' := (c.sys.grid b').orbit_own a'.2.1 d'
  have eq := c.tr.inj _ _ _ a.2.2 a'.2.2
  obtain ⟨rfl,rfl,h⟩ := c.sys.unique _ _ _ _ _ _ _ _ a.1 a'.1 g g' eq
  have de := (c.ordinal_pin a.1 g a.2.2).symm.trans (c.ordinal_pin a'.1 g' a'.2.2)
  subst d'
  exact ⟨rfl,rfl,rfl,(c.sys.grid _).orbit_injective _ h⟩

theorem recover (hx : x ∈ C.base) (q : Mount.Phase c.row.book) (r : Bool)
    {d : ℕ} {z : ℝ} (hd : d < c.sys.width q.b) (hz : (c.sys.grid q.b).Own d z)
    (addr : c.mount.addr q.b z = c.row.coord x) :
    let y := tip (C:=C) r x
    let side := legAt (c.mount.side q.b) r
    c.delivered q.b side z = some y ∧ c.ordinal y = d ∧
    ∃! u, c.Decode y q.b side d u ∧ (c.sys.grid q.b).orbit u d = z := by
  intro y side
  have pin := c.mount.atPin q hd hz r
  rw [addr] at pin
  have live : c.delivered q.b side z = some y := by
    unfold delivered side sys
    rw [← pin]
    exact c.pins hx r
  obtain ⟨u,h,eq⟩ := c.mount.seeds q.b z d hz
  have dec : c.Decode y q.b side d u := ⟨hd,h,by rw [eq]; exact live⟩
  exact ⟨live,c.ordinal_pin hd hz live,u,⟨dec,eq⟩,
    fun _ t => (c.decode_unique t.1 dec).2.2.2⟩

theorem exact_boundary (hx : x ∈ C.base) (q : Mount.Phase c.row.book) (r : Bool)
    {d : ℕ} (hd : d < c.sys.width q.b)
    (addr : c.mount.addr q.b ((c.sys.grid q.b).z d) = c.row.coord x) :
    c.Decode (tip (C:=C) r x) q.b (legAt (c.mount.side q.b) r) d ((c.sys.grid q.b).z 0) ∧
      c.ordinal (tip (C:=C) r x) = d := by
  have a := c.recover hx q r hd ((c.sys.grid q.b).endpoint d) addr
  exact ⟨⟨hd,(c.sys.grid q.b).endpoint 0,by rw [Grid.orbit_endpoint]; exact a.1⟩,a.2.1⟩
end Chart
end MISR.Integration.Destination.Native.Reseal
