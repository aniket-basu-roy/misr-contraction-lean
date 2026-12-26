module
public import ResPins
public import IntactTransport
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

namespace Chart
variable (c : Chart m i C)

theorem read_iff (walk : allow C w) :
    c.permits w ↔ ∃ u, Carries c.tr.send u w ∧ c.row.book.legal u := by
  apply c.row.permitted_iff c.tr (ARegion:=fun _ => True)
  refine ⟨walk.1,?_⟩
  intro f hf
  obtain ⟨z,_,e⟩ := walk.2 _ hf
  obtain ⟨x,y,a,h⟩ := c.trace.back_edge e
  exact ⟨(x,y),c.row.book.all_arc (c.row.book.forget (c.row.arcOfEdge a)),h⟩

theorem read_carried (walk : allow C w) (h : Carries c.tr.send u w) :
    c.table w ↔ c.row.book.legal u := by
  constructor
  · intro test
    obtain ⟨z,carr,leg⟩ := (c.read_iff walk).mp test.2
    exact carr.unique c.tr.inj h ▸ leg
  · intro leg
    exact ⟨walk,(c.read_iff walk).mpr ⟨u,h,leg⟩⟩

theorem identity (a : RowChart m i L A) (h : Mount a.book) (reg : Regular A)
    (walk : allow A w) : (initial a h reg).table w ↔ a.book.legal w :=
  (initial a h reg).read_carried walk (unitWord w)

theorem table_one (g : guard C x y) : c.table [(x,y)] :=
  ⟨⟨trivial,fun _ h => by rw [List.mem_singleton.mp h]; exact g⟩,c.row.permitted_one c.tr _⟩

theorem carry_iff (whole : wholePart C W) (live : saved F (C,W))
    (graph : ∀ x y, U.send x = some y ↔ F x y)
    (old : allow C u) (cur : allow (transport C W F) w) (h : Carries U.send u w) :
    (c.step U whole live graph).table w ↔ c.table u := by
  let d := c.step U whole live graph
  constructor
  · intro test
    obtain ⟨z,g,leg⟩ := (d.read_iff cur).mp test.2
    obtain ⟨p,past,new⟩ := factorWord (T:=c.tr) (U:=U) g
    rw [new.unique U.inj h] at past
    exact (c.read_carried old past).mpr leg
  · intro test
    obtain ⟨z,g,leg⟩ := (c.read_iff old).mp test.2
    exact (d.read_carried cur (composeWord g h)).mpr leg

theorem invert (reg : Regular C) (whole : wholePart C W) (live : saved (change G J R V) (C,W))
    (cur : allow (transport C W (change G J R V)) w) :
    ∃ u, Carries (fromChange bd).send u w ∧ allow C u ∧ ∀ e ∈ u, piece (C,W) e.1 e.2 := by
  have hw : Through (change G J R V) (fun x y => guard C x y ∧ piece (C,W) x y) w := by
    refine ⟨cur.1,?_⟩
    intro f hf
    have g := cur.2 f hf
    obtain ⟨z,_,arc⟩ := g
    have e := edges_weaken (fun _ h => h.1) arc
    rw [edges_transport live.2 bd.transfer] at e
    obtain ⟨x,y,a,b,p⟩ := e
    exact ⟨x,y,a,b,((Intact.guard_iff reg whole live bd.transfer a b).mp (cur.2 f hf)).1,p⟩
  obtain ⟨v,h,sw,each⟩ := hw.invert bd
  exact ⟨v,h,⟨sw,fun e he => (each e he).1⟩,fun e he => (each e he).2⟩

theorem panel_iff (whole : wholePart C W) (live : saved (change G J R V) (C,W))
    (cur : allow (transport C W (change G J R V)) w) :
    (c.panel bd whole live).table w ↔
      ∃ u, Carries (fromChange bd).send u w ∧ c.table u := by
  obtain ⟨u,g,old,_⟩ := invert bd c.trace.valid whole live cur
  rw [panel,c.carry_iff whole live (change_iff bd) old cur g]
  constructor
  · exact fun t => ⟨u,g,t⟩
  · rintro ⟨v,h,t⟩
    exact h.unique (fromChange bd).inj g ▸ t

end Chart
end MISR.Integration.Destination.Native.Reseal
