module
public import ResHistory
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
variable {B : Cell} {src : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family src N} {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} (bd : Bounded G H J K R V)

/-- The root book supplies physical pins, grids and run permissions.
Only the surviving row domain is reindexed. -/
structure Chart (m i : ℕ) (C : Cycle s) where
  count : ℕ
  matching : Tick → Option Tick
  layer : Space count matching
  root : Cycle s
  row : RowChart m i layer root
  mount : Mount row.book
  steps : List Change
  history : History root steps C

namespace Chart

def initial (a : RowChart m i L A) (h : Mount a.book) (reg : Regular A) : Chart m i A :=
  ⟨n,mate,L,A,a,h,[],.first reg⟩

variable (c : Chart m i C)

def step (U : Change) (whole : wholePart C W) (live : saved F (C,W))
    (graph : ∀ x y, U.send x = some y ↔ F x y) : Chart m i (transport C W F) :=
  {c with steps := U::c.steps, history := .extend c.history whole live graph}

noncomputable def panel (whole : wholePart C W) (live : saved (change G J R V) (C,W)) :
    Chart m i (transport C W (change G J R V)) :=
  c.step (fromChange bd) whole live (change_iff bd)

abbrev sys := c.row.book.system
abbrev tr := chain c.steps
abbrev trace := c.history.trace

def permits (w : Word Tick) := c.row.permitted c.tr w

def table (w : Word Tick) := allow C w ∧ c.permits w

def authorized (f : Tick × Tick) := c.tr.image (Authorized c.row.book) f

noncomputable def flag := c.tr.painted c.row.book.F

def delivered (b : c.row.book.K) (r : Bool) (z : ℝ) := c.tr.send (c.sys.pin b r z)

noncomputable def ordinal (y : Tick) := c.sys.postOwner c.tr.send y

noncomputable def boundary (f : Tick × Tick) := c.sys.postLabel c.tr.send f

theorem ordinal_pin {b : c.row.book.K} {d : ℕ} {z : ℝ} (hd : d < c.sys.width b)
    (own : (c.sys.grid b).Own d z) {r : Bool} (p : c.delivered b r z = some y) :
    c.ordinal y = d :=
  (c.sys.post_owner c.tr.inj p).trans (c.sys.owner_pin _ hd own)

theorem endpoint {b : c.row.book.K} {d : ℕ} (hd : d < c.sys.width b)
    {r : Bool} (p : c.delivered b r ((c.sys.grid b).z d) = some y) : c.ordinal y = d :=
  c.sys.post_endpoint c.tr.inj hd r p

theorem jump (Q : Run c.sys) {j : ℕ} (hj : j < Q.n)
    (sent : CarriesEdge c.steps (Q.jump j) f) :
    c.boundary f = max (Q.cell j) (Q.cell (j+1)) := by
  have d := physical.mpr sent
  exact (c.sys.post_label c.tr.inj (e:=Q.jump j) (f:=f) d.1 d.2).trans (Q.jump_label j hj)

theorem marked (σ : Stamps m) (P : Versions m) (mark : σ e = some (P,c.sys.label e))
    (sent : Sent c.tr.send e f) :
    Birth.through σ c.steps f = some (P,c.boundary f) ∧
    P.atIdx (c.boundary f % P.size) = P.atIdx (c.sys.label e % P.size) := by
  have eq : c.boundary f = c.sys.label e :=
    c.sys.post_label c.tr.inj (e:=e) (f:=f) sent.1 sent.2
  rw [eq,(physical.mp sent).read σ,mark]
  exact ⟨rfl,rfl⟩

theorem authorized_iff (sent : Sent c.tr.send e f) :
    c.authorized f ↔ Authorized c.row.book e := by
  refine ⟨?_,fun h => ⟨_,h,sent⟩⟩
  rintro ⟨d,h,t⟩
  exact sent_unique t sent ▸ h

end Chart
end MISR.Integration.Destination.Native.Reseal
