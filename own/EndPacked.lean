module
public import EndOutput

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
open EndFiber EndMissing
variable [LE X] [LT X] {N m : Nat} {mate next : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {T : Transfer P X} {C : Catalog m L}
    {E : C.EventsAt} {k : Fin m}

namespace Catalog

variable [Std.IsLinearOrder X] {p : List (C.Request T E k)} {M : Nat}
    {A : Layer X P X M next} (H : EndOutput p A)
namespace EndOutput

/-- One source piece witnesses the entire row list. The quantifier
over parameters comes after the choice of source piece. -/
theorem read (H : EndOutput p A) (i : Fin M) (live : ∃ x, (A.rows i).dom x) :
    ∃ J ∈ p, ∀ x, (A.rows i).dom x → ∀ z w, (A.rows i).Adj x z w →
      T.image (J.book.Arc J.region) (z,w) := by
  obtain ⟨J,m,u⟩ := H.origin i live
  exact ⟨J,m,fun x h z w e => (u x h z w e).image J.inside⟩

theorem forward (H : EndOutput p A) (i : Fin M) (x : X) (h : (A.rows i).dom x) :
    C.produced T E k (rowWord (matchOf next) ((A.rows i).entry x) (A.rows i).d) := by
  obtain ⟨J,_,edges⟩ := H.read i ⟨x,h⟩
  refine .inr (.inr ⟨J.r,.inr ⟨J.a,J.broken,?_⟩⟩)
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  exact edges x h _ _ ⟨j,List.mem_range.mp hj,.inl ⟨rfl,rfl⟩⟩

theorem walk (H : EndOutput p A) {w : Word (Copy P X)} (hw : A.pathOffer w) :
    ∃ J ∈ p, T.walk (J.book.Arc J.region) w ∧ hits (T.painted J.book.F) w ≤ 1 := by
  have sw := (A.path_read hw).1
  obtain ⟨i,_,x,hx,b,l,r,e⟩ := hw
  obtain ⟨J,mem,edges⟩ := H.read i ⟨x,hx⟩
  have whole : T.walk (J.book.Arc J.region) w := by
    refine ⟨sw,?_⟩
    intro f hf
    have h : f ∈ outward (matchOf next) ((A.rows i).entry x) (A.rows i).d b := by
      rw [e]; simp [hf]
    apply edges x hx
    cases b
    · change f ∈ rowWord _ _ _ at h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      exact ⟨j,List.mem_range.mp hj,.inl ⟨rfl,rfl⟩⟩
    · change f ∈ back (rowWord _ _ _) at h
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      exact ⟨j,List.mem_range.mp hj,.inr ⟨rfl,rfl⟩⟩
  exact ⟨J,mem,whole,J.book.broken_count T J.broken whole⟩

end EndOutput

theorem packed_from_ends (p : ∀ k, List (C.Request T E k))
    {out : Nat → Layer X P X M next}
    (h : ∀ k : Fin m, EndOutput (p k) (out k.val)) :
    C.Packed T E out where
  paths k i _ := (h k).forward i
  cycles := by
    rintro k ⟨i,cyc,live⟩
    exact False.elim (Bool.false_ne_true (((h k).path i live).symm.trans cyc))

variable (maps : C.HasMaps) (matched : C.Matched) (carry : CarriedMate T mate next)

include maps matched carry in
/-- Simultaneous assembly across versions, using only distinct
source pieces and the common copy transfer. -/
theorem assemble_ends (jobs : ∀ k, List (C.Request T E k))
    (distinct : ∀ k, ((jobs k).map Request.key).Nodup) :
    ∃ M, ∃ out : Nat → Layer X P X M next,
      (∀ k : Fin m, EndOutput (jobs k) (out k.val)) ∧
      C.Packed T E out ∧ LocalLift m T.send (oldOffers L) (oldOffers out) := by
  let f := fun k => (jobs k).map (fun J => J.component maps matched carry)
  have dis (k : Fin m) : (f k).Pairwise Component.apart := by
    let p := (jobs k).map (fun J => J.located maps matched carry)
    have nd : (p.map Located.key).Nodup := by
      unfold p
      rw [List.map_map]
      exact distinct k
    have h := Located.disjoint nd
    unfold p at h
    rw [List.map_map] at h
    exact h
  obtain ⟨M,out,rep⟩ := Component.combine f dis
  have h : ∀ k : Fin m, EndOutput (jobs k) (out k.val) :=
    fun k => endOutput_of_rep maps matched carry (rep k)
  have packed := packed_from_ends jobs h
  exact ⟨M,out,h,packed,C.packed_lift T E out packed⟩

end Catalog

end MISR.Walk.Overlay.Cyclic

