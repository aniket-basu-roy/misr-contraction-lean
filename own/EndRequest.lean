module
public import EndSpec
public import EndMissing

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
open EndFiber EndMissing
variable [LE X] [LT X] {N m : Nat} {mate next : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {T : Transfer P X} {C : Catalog m L}
    {E : C.EventsAt} {k : Fin m}

namespace Catalog

/-- Input on one uniform piece. The failure and transfer geometry
are checked on source rows. No end strips or target paths are supplied. -/
structure Request (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt) (k : Fin m) where
  r : Live (L k.val)
  a : X
  live : (C.book k r).piece (E k r) T a a
  fail : ∃ j, j ≤ ((L k.val).rows r.val).d ∧ ¬ Joined T.send (((L k.val).rows r.val).entry a j)
  panels : PanelMaps T ((L k.val).rows r.val) ((C.book k r).piece (E k r) T a)

namespace Request
variable (J : C.Request T E k)

abbrev strip := (L k.val).rows J.r.val
abbrev book := C.book k J.r
abbrev region := J.book.piece (E k J.r) T J.a
def key : Fin N × (X → Prop) := (J.r.val,J.region)

abbrev vertex (v : P × X) := EndVertex T J.strip J.region v
abbrev edge (z w : Copy P X) := EndEdge T J.book J.region z w

variable [Std.IsLinearOrder X]

theorem inside (x : X) (h : J.region x) : J.strip.dom x := (statusCell.point h).2.1

theorem broken : Broken T.send J.strip J.region := by
  intro t ht dt
  obtain ⟨i,le,bad⟩ := J.fail
  exact ⟨i,le,fun h => bad ((statusCell.uniform _ _ _ _ t J.a ht dt J.live
    (J.inside J.a J.live) i le).mp h)⟩

theorem realize (maps : C.HasMaps) (matched : C.Matched) (carry : CarriedMate T mate next) :
    ∃ A : Component next, EndSpec T J.book J.region A := by
  obtain ⟨R,g⟩ := maps k J.r false
  exact assemble_ends g (matched k J.r) carry
    (EndMissing.Data.fromPiece C T E k J.r J.a next J.panels carry) J.broken

variable {A : Component next} (h : EndSpec T J.book J.region A)
include h

theorem forward (j : Fin A.size) (t : X) (ht : (A.layer.rows j).dom t) :
    C.produced T E k
      (rowWord (matchOf next) ((A.layer.rows j).entry t) (A.layer.rows j).d) := by
  refine .inr (.inr ⟨J.r,.inr ⟨J.a,J.broken,?_⟩⟩)
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  let c := (A.layer.rows j).entry t
  have prim : A.layer.Primitive (flip (c i)) (c (i+1)) :=
    ⟨j,t,ht,i,List.mem_range.mp hi,.inl ⟨rfl,rfl⟩⟩
  exact ((h.edges _ _).mp prim).image J.inside

theorem stored : C.StoredAt T E k A.layer := by
  constructor
  · exact fun j _ => J.forward h j
  · rintro ⟨i,cyc,_⟩
    exact False.elim (Bool.false_ne_true ((h.paths i).symm.trans cyc))

def locate (ok : EndSpec T J.book J.region A) : C.Located T E k next where
  r := J.r
  a := J.a
  item := A
  source v a := ((ok.covers v).mp a).source J.inside
  stored := J.stored ok

theorem all_walks {w : Word (Copy P X)} (walk : A.layer.pathOffer w) :
    T.walk (J.book.Arc J.region) w ∧ hits (T.painted J.book.F) w ≤ 1 := by
  obtain ⟨sw,sub⟩ := A.layer.path_read walk
  have good : T.walk (J.book.Arc J.region) w :=
    ⟨sw,fun e he => ((h.edges _ _).mp (sub e he).1).image J.inside⟩
  exact ⟨good,J.book.broken_count T J.broken good⟩

end Request
end Catalog

end MISR.Walk.Overlay.Cyclic

