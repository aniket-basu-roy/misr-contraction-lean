module
public import ResSeal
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

/-- Full formal edges are available for lifting. The protected view is
their restriction to guards. This distinction matters at the next gap. -/
def formal (C : Cycle s) (w : Word Tick) :=
  Switches flip w ∧ ∀ e ∈ w, edges C C.base e.1 e.2

namespace Chart
variable (c : Chart m i C)

def full (w : Word Tick) := formal C w ∧ c.permits w

def Available (L : Space n mate) := ∀ w, c.full w → L.offer w

theorem projection : c.table w ↔ allow C w ∧ c.full w := by
  refine ⟨fun h => ⟨h.1,⟨h.1.1,?_⟩,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  intro e he
  obtain ⟨_,_,a⟩ := h.1.2 e he
  exact edges_weaken (fun _ h => h.1) a

theorem full_one (a : edges C C.base x y) : c.full [(x,y)] :=
  ⟨⟨trivial,fun _ h => by rw [List.mem_singleton.mp h]; exact a⟩,c.row.permitted_one c.tr _⟩

theorem full_iff (walk : formal C w) :
    c.full w ↔ ∃ u, Carries c.tr.send u w ∧ c.row.book.legal u := by
  have g : c.tr.walk (c.row.book.Arc (fun _ => True)) w := by
    refine ⟨walk.1,?_⟩
    intro f hf
    have a := edges_weaken (J:=part C Set.univ) (fun _ hx => ⟨hx,Set.mem_univ _⟩) (walk.2 f hf)
    obtain ⟨x,y,a,h⟩ := c.trace.back_edge a
    exact ⟨(x,y),c.row.book.all_arc (c.row.book.forget (c.row.arcOfEdge a)),h⟩
  exact ⟨fun h => (c.row.permitted_iff c.tr g).mp h.2,
    fun h => ⟨walk,(c.row.permitted_iff c.tr g).mpr h⟩⟩

theorem initialAvailable (a : RowChart m i L A) (h : Mount a.book) (reg : Regular A) :
    (initial a h reg).Available L := by
  intro w ok
  obtain ⟨u,g,leg⟩ := ((initial a h reg).full_iff ok.1).mp ok
  have eq := g.unique unitChange.inj (unitWord w)
  subst u
  exact a.book.native_offer a.stored leg

theorem panel_full (whole : wholePart C W) (live : saved (change G J R V) (C,W))
    (cur : formal (transport C W (change G J R V)) w) :
    (c.panel bd whole live).full w ↔
      ∃ u, Carries (fromChange bd).send u w ∧ c.full u := by
  let d := c.panel bd whole live
  have img : Through (change G J R V) (piece (C,W)) w := by
    refine ⟨cur.1,fun e he => ?_⟩
    have a := cur.2 e he
    rw [edges_transport live.2 bd.transfer] at a
    exact a
  obtain ⟨u,h,sw,each⟩ := img.invert bd
  have old : formal C u := ⟨sw,fun e he => edges_weaken (fun _ h => h.1) (each e he)⟩
  rw [d.full_iff cur]
  constructor
  · rintro ⟨z,g,leg⟩
    obtain ⟨p,past,new⟩ := factorWord (T:=c.tr) (U:=fromChange bd) g
    rw [new.unique (fromChange bd).inj h] at past
    exact ⟨_,h,(c.full_iff old).mpr ⟨z,past,leg⟩⟩
  · rintro ⟨p,g,t⟩
    obtain ⟨z,l,leg⟩ := (c.full_iff t.1).mp t
    exact ⟨z,composeWord l g,leg⟩

end Chart
end MISR.Integration.Destination.Native.Reseal
