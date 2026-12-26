module
public import CutExact
@[expose] public section

/-! Rebuilding preserves the original phase data of every surviving old
cycle. We use the whole-list equality of the actual installation, so no
choice of a fresh permission book or a new phase origin is involved. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.StripFamily (protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n N m i : ℕ} {mate next : Tick → Option Tick}
    {L : Space n mate} {Y : Space N next} {C : Cycle s} {p : Slice s}

/-- Change the storage slot, keeping even the type of blocks, the
classifier and the full original system definitionally unchanged. -/
def carryBook {S T : Strip ℝ (Set Cell) ℝ} (d : Book m i S) (eq : T = S) :
    Book m i T where
  K := d.K
  A := d.A
  M := d.M
  F := d.F
  opposite := d.opposite
  system := d.system
  turn := d.turn
  unturn := d.unturn
  fswap := d.fswap
  ends := by rw [eq]; exact d.ends
  cold := by rw [eq]; exact d.cold
  hot := d.hot
  motion := by rw [eq]; exact d.motion

theorem carryBook_legal {S T : Strip ℝ (Set Cell) ℝ} (d : Book m i S) (eq : T = S)
    (w : Word Tick) : (carryBook d eq).legal w ↔ d.legal w := by
  subst T
  rfl

theorem carryBook_native {u : Fin n} {v : Fin N} {d : Book m i (L.rows u)}
    (hn : d.Native L u) (eq : Y.rows v = L.rows u)
    (words : Y.cyclicWords v = L.cyclicWords u) :
    (carryBook d eq).Native Y v := by
  refine ⟨?_,?_⟩
  · rw [eq]; exact hn.1
  intro w h
  rw [words,carryBook_legal]
  apply hn.2
  intro e he
  have he' := h e he
  change (Y.rows v).touches e.1 ∧ (Y.rows v).touches e.2 at he'
  rw [eq] at he'
  exact he'

structure Reindex (a : RowChart m i L C) (Y : Space N next) where
  slot : Fin N
  row : Y.rows slot = L.rows a.slot
  words : Y.cyclicWords slot = L.cyclicWords a.slot

namespace Reindex
variable {a : RowChart m i L C} (r : Reindex a Y)

def chart : RowChart m i Y C where
  slot := r.slot
  book := carryBook a.book r.row
  stored := carryBook_native a.stored r.row r.words
  coord := a.coord
  len := by rw [r.row]; exact a.len
  live := by rw [r.row]; exact a.live
  row := by rw [r.row]; exact a.row
  turn := by
    intro x hx y hy hxy
    change a.book.turn (C.row (Y.rows r.slot).d x,other (C.row 0 y))
    rw [r.row]
    exact a.turn x hx y hy hxy

theorem system : r.chart.book.system = a.book.system := rfl
theorem family (b : a.book.K) :
    r.chart.book.system.family b = a.book.system.family b := rfl
theorem label (e : Tick × Tick) :
    r.chart.book.system.label e = a.book.system.label e := rfl

theorem last : (Y.rows r.chart.slot).d = (L.rows a.slot).d :=
  Nat.succ.inj (r.chart.len.trans a.len.symm)

variable {a : RowChart m i L p.1} (r : Reindex a Y)

def origin (o : Origin p a) : Origin p r.chart :=
  ⟨o.b,o.rank,o.valid,o.who,o.enabled,o.idx,o.bound,o.order,
    by rw [r.last]; exact o.pin,o.unitStep,o.rest,o.locate,o.advance⟩

theorem tile (o : Origin p a) : (r.origin o).tile = o.tile := rfl

def orbit (g : OrbitChart p a) : OrbitChart p r.chart :=
  ⟨g.b,g.rank,g.valid,g.who,g.enabled,g.width,g.coord,g.order,g.range,g.step,
    by rw [r.last]; exact g.ends,g.lists,g.belongs,g.simple,g.disjoint,g.single,g.adjacent⟩

def oldOrigin (o : Origin p r.chart) : Origin p a :=
  ⟨o.b,o.rank,o.valid,o.who,o.enabled,o.idx,o.bound,o.order,
    by rw [← r.last]; exact o.pin,o.unitStep,o.rest,o.locate,o.advance⟩

theorem cut (o : Origin p a) (x y : Tick) : (r.origin o).cut x y ↔ o.cut x y := Iff.rfl

/-- In particular, the fallback for a window with no origin cannot
newly apply merely because the layer was rebuilt. -/
theorem policy {F : Lax610153.Walks.System} {T : Fin s → Set ℝ} :
    Policy F p r.chart T ↔ Policy F p a T := by
  constructor
  · rintro (gap|⟨ng,⟨o,eq⟩|⟨no,cold⟩⟩)
    · exact .inl gap
    · exact .inr ⟨ng,.inl ⟨r.oldOrigin o,eq⟩⟩
    · exact .inr ⟨ng,.inr ⟨fun ⟨o⟩ => no ⟨r.origin o⟩,cold⟩⟩
  · rintro (gap|⟨ng,⟨o,eq⟩|⟨no,cold⟩⟩)
    · exact .inl gap
    · exact .inr ⟨ng,.inl ⟨r.origin o,eq⟩⟩
    · exact .inr ⟨ng,.inr ⟨fun ⟨o⟩ => no ⟨r.oldOrigin o⟩,cold⟩⟩

end Reindex

variable {M : Family s} {F : Lax610153.Walks.System}

def reindexedRows (rows : Rows m i L M)
    (z : ∀ C hc, Reindex (rows C hc) Y) : Rows m i Y M :=
  fun C hc => (z C hc).chart

theorem reindexedTracked {rows : Rows m i L M} (z : ∀ C hc, Reindex (rows C hc) Y)
    {x y : Tick} {P : Versions m} {label : ℕ} (h : Tracked rows F x y P label) :
    Tracked (reindexedRows rows z) F x y P label := by
  refine ⟨h.1,?_⟩
  intro q hc mv ng u v ux vy pair _ hot
  obtain ⟨o,f,l⟩ := h.2 q hc mv ng u v ux vy pair hot
  exact ⟨(z _ hc).origin o,f,l⟩

theorem reindexedTracked_iff {rows : Rows m i L M} (z : ∀ C hc, Reindex (rows C hc) Y)
    {x y : Tick} {P : Versions m} {label : ℕ} :
    Tracked (reindexedRows rows z) F x y P label ↔ Tracked rows F x y P label := by
  refine ⟨?_,reindexedTracked z⟩
  intro h
  refine ⟨h.1,?_⟩
  intro q hc mv ng u v ux vy pair _ hot
  obtain ⟨o,f,l⟩ := h.2 q hc mv ng u v ux vy pair hot
  exact ⟨(z _ hc).oldOrigin o,f,l⟩

theorem reindexedFitted {rows : Rows m i L M} (z : ∀ C hc, Reindex (rows C hc) Y)
    {D : Set (Slice s)} {div : Division M.rings F D} {Z : Split F D} :
    Fitted (reindexedRows rows z) div Z ↔ Fitted rows div Z := by
  constructor
  · exact fun h p hp => ((z _ (div.parent _ hp.1)).policy (p:=p)).mp (h p hp)
  · exact fun h p hp => ((z _ (div.parent _ hp.1)).policy (p:=p)).mpr (h p hp)

variable {J : Type} {layers : ℕ → Space n mate} {B : Plan J ℝ m layers}
    (R : Plan.Round B) (W : Plan.Round.Permissions J ℝ (Set Cell) m n)
    (out : ℕ → Space N R.next) (h : R.Packed W out) (k : Fin m)
include h

/-- A primitive cyclic list carries its original physical stamp and
width bound through another installation, even before a geometric row
chart has been chosen. The stamp can come from an earlier round. -/
theorem carryInstalled {u : Fin n} (d : Book m k.val ((layers k.val).rows u))
    (hn : d.Native (layers k.val) u) (live : ∃ t, ((layers k.val).rows u).dom t)
    (stamp : Tick × Tick → Option (Versions m × ℕ))
    (width : ∀ b, d.system.width b ≤ m)
    (origin : ∀ e, d.turn e → ∀ b, stamp e = some (d.system.family b,d.system.label e)) :
    ∃ v : Fin N, (out k.val).rows v = (layers k.val).rows u ∧
      (out k.val).cyclicWords v = (layers k.val).cyclicWords u ∧
      ∃ D : Book m k.val ((out k.val).rows v),
        D.Native (out k.val) v ∧ D.turn = d.turn ∧ D.F = d.F ∧
        (∀ b, D.system.width b ≤ m) ∧
        ∀ e, D.turn e → ∀ b, stamp e = some (D.system.family b,D.system.label e) := by
  obtain ⟨j,rows,words⟩ := R.cycle_unchanged W out h k u hn.1 live
  exact ⟨j,rows,words,carryBook d rows,carryBook_native hn rows words,rfl,rfl,width,origin⟩

theorem reindexInstalled (a : RowChart m k.val (layers k.val) C)
    (live : C.base.Nonempty) : Nonempty (Reindex a (out k.val)) := by
  obtain ⟨x,hx⟩ := live
  obtain ⟨j,rows,words⟩ :=
    R.cycle_unchanged W out h k a.slot a.stored.1 ⟨a.coord x,a.live x hx⟩
  exact ⟨⟨j,rows,words⟩⟩

/-- One choice of new slots serves all old cycles and every subsequent
subdivision, independently of the pending decision or transfer. -/
noncomputable def installedRows (rows : Rows m k.val (layers k.val) M)
    (reg : ∀ C ∈ M.rings, Regular C) :
    ∀ C hc, Reindex (rows C hc) (out k.val) :=
  fun C hc => Classical.choice (reindexInstalled R W out h k (rows C hc) (reg C hc).band.nonempty)

theorem installedPrimitive (x y : Tick) :
    (layers k.val).Primitive x y ↔ (out k.val).Primitive x y ∧ ¬R.BridgeEdge k x y := by
  rw [R.packed_edges W out h k,R.primitive_edges k W]
  exact ⟨fun p => ⟨.inl p,fun b => R.inherited_disjoint k b p⟩,
    fun ⟨p,b⟩ => p.resolve_right b⟩

end MISR.Integration.Destination.Native
