module
public import ResChain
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
inductive History {s : ℕ} (A : Cycle s) : List Change → Cycle s → Prop
  | first (reg : Regular A) : History A [] A
  | extend {fs : List Change} {C : Cycle s} {W : Set ℝ} {F : Lax610153.Walks.System} {U : Change}
      (prev : History A fs C) (whole : wholePart C W) (live : saved F (C,W))
      (graph : ∀ x y, U.send x = some y ↔ F x y) :
      History A (U::fs) (transport C W F)

structure Trace (A : Cycle s) (fs : List Change) (C : Cycle s) : Prop where
  start : Regular A
  valid : Regular C
  len : C.len = A.len
  h : C.h = A.h
  num : C.num = A.num
  shift : C.shift = A.shift
  sub : C.base ⊆ A.base
  ports : ∀ j < C.len, ∀ x ∈ C.base,
    (chain fs).send (A.row j x) = some (C.row j x) ∧
    (chain fs).send (other (A.row j x)) = some (other (C.row j x))

theorem History.panel (prev : History A fs C) (whole : wholePart C W)
    (live : saved (change G J R V) (C,W)) :
    History A (fromChange bd :: fs) (transport C W (change G J R V)) :=
  .extend prev whole live (change_iff bd)

theorem History.trace (hist : History A fs C) : Trace A fs C := by
  induction hist with
  | first reg => exact ⟨reg,reg,rfl,rfl,rfl,rfl,fun _ h => h,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | extend prev whole live graph ih =>
    refine ⟨ih.start,live.1,ih.len,ih.h,ih.num,ih.shift,fun _ hx => ih.sub hx.1,?_⟩
    intro j hj x hx
    obtain ⟨f,g⟩ := live.2 j hj x hx
    obtain ⟨a,b⟩ := ih.ports j hj x hx.1
    exact ⟨compose a ((graph _ _).mpr f),compose b ((graph _ _).mpr g)⟩

namespace Trace
variable (r : Trace A fs C)
include r

theorem domain (whole : wholePart C W) : wholePart A W := by
  refine ⟨whole.1,whole.2.1,Set.Subset.trans whole.2.2.1 (Set.image_mono r.sub),?_⟩
  rw [← r.h,← r.num,← r.shift]
  exact whole.2.2.2

theorem moving (mv : Moving (C,W)) : Moving (A,W) := by
  obtain ⟨t,ht,ne,eq⟩ := mv
  refine ⟨t,Set.image_mono r.sub ht,?_,?_⟩
  · change A.h t ≠ t
    rw [← r.h]
    exact ne
  · change W = block A.h A.num s A.shift t
    rw [← r.h,← r.num,← r.shift]
    exact eq

theorem part_eq (sub : X ⊆ time '' C.base) : part C X = part A X := by
  ext z
  refine ⟨fun h => ⟨r.sub h.1,h.2⟩,fun h => ?_⟩
  obtain ⟨p,hp,e⟩ := sub h.2
  have same := r.start.band.fixed p (r.sub hp) z h.1
  have eq : p = z := Prod.ext (Prod.ext same.1 e) same.2
  exact ⟨eq ▸ hp,h.2⟩

theorem arc_back (a : arc C (part C W) x y) :
    ∃ z t, arc A (part A W) z t ∧ Sent (chain fs).send (z,t) (x,y) := by
  obtain ⟨p,hp,j,hj,q,hq,l,hl,step,rfl,rfl⟩ := a
  refine ⟨_,_,⟨p,⟨r.sub hp.1,hp.2⟩,j,hj.trans_eq r.len,q,⟨r.sub hq.1,hq.2⟩,l,
    hl.trans_eq r.len,?_,rfl,rfl⟩,(r.ports j hj p hp.1).1,(r.ports l hl q hq.1).2⟩
  unfold advance
  rw [← r.len,← r.h]
  exact step

theorem back_edge (a : edges C (part C W) x y) :
    ∃ z t, edges A (part A W) z t ∧ Sent (chain fs).send (z,t) (x,y) := by
  rcases a with a|a
  · obtain ⟨z,t,h,g⟩ := r.arc_back a
    exact ⟨_,_,.inl h,g⟩
  · obtain ⟨z,t,h,g⟩ := r.arc_back a
    exact ⟨_,_,.inr h,g.2,g.1⟩

theorem arc_fwd (sub : W ⊆ time '' C.base) (a : arc A (part A W) e.1 e.2)
    (sf : Sent (chain fs).send e f) : arc C (part C W) f.1 f.2 := by
  obtain ⟨p,hp,j,hj,q,hq,l,hl,step,a,b⟩ := a
  rw [← r.part_eq sub] at hp hq
  rw [← r.len] at hj hl
  refine ⟨p,hp,j,hj,q,hq,l,hl,?_,?_,?_⟩
  · unfold advance
    rw [r.len,r.h]
    exact step
  · exact Option.some.inj ((r.ports j hj p hp.1).1.symm.trans (by rw [a]; exact sf.1))
  · exact Option.some.inj ((r.ports l hl q hq.1).2.symm.trans (by rw [b]; exact sf.2))

theorem fwd_edge (sub : W ⊆ time '' C.base) (a : edges A (part A W) e.1 e.2)
    (sf : Sent (chain fs).send e f) : edges C (part C W) f.1 f.2 := by
  rcases a with a|a
  · exact .inl (r.arc_fwd sub a sf)
  · exact .inr (r.arc_fwd (e:=e.swap) (f:=f.swap) sub a ⟨sf.2,sf.1⟩)

end Trace
end MISR.Integration.Destination.Native.Reseal
