module
public import EndBatchPack

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}

/-- A vertex is accounted for by a transferred port from this source
piece. The other port may have been lost or sent elsewhere. -/
def Transfer.fromPiece (T : Transfer P X) (S : Strip X P X) (V : X → Prop) (v : P × X) :=
  ∃ z w, OnList S V z ∧ T.send z = some w ∧ w.1 = v

theorem Transfer.common_piece (T : Transfer P X) (G : Layer X P X N mate)
    {s q : Fin N} {V W : X → Prop} {v : P × X}
    (a : T.fromPiece (G.rows s) V v) (b : T.fromPiece (G.rows q) W v) :
    s = q ∧ ∃ x, V x ∧ W x := by
  obtain ⟨z,c,⟨x,i,hx,hi,dx,zi⟩,p,cv⟩ := a
  obtain ⟨y,d,⟨t,j,ht,hj,dt,yj⟩,r,dv⟩ := b
  have same := T.level z y c d p r (cv.trans dv.symm)
  have first : G.rowAt s i x z.1 := ⟨hi,dx,zi⟩
  have other : G.rowAt q j t z.1 := ⟨hj,dt,yj.trans same.symm⟩
  obtain ⟨sq,_,xt⟩ := G.row_unique first other
  exact ⟨sq,x,hx,xt.symm ▸ ht⟩

namespace Catalog
variable [LT X]

/-- A component indexed by a source cycle and a representative of its
unopened piece. Distinct representatives may encode the same piece. -/
structure Located (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)
    (k : Fin m) (next : Copy P X → Option (Copy P X)) where
  r : Live (L k.val)
  a : X
  item : Component next
  source : ∀ v, item.layer.covered v →
    T.fromPiece ((L k.val).rows r.val) ((C.book k r).piece (E k r) T a) v
  stored : C.StoredAt T E k item.layer

namespace Located
variable {C : Catalog m L} {T : Transfer P X} {E : C.EventsAt} {k : Fin m}
    {next : Copy P X → Option (Copy P X)}

def key (A : C.Located T E k next) : Fin N × (X → Prop) :=
  (A.r.val, (C.book k A.r).piece (E k A.r) T A.a)

variable [Std.IsLinearOrder X]

theorem apart {A B : C.Located T E k next} (ne : A.key ≠ B.key) :
    A.item.apart B.item := by
  intro v left right
  obtain ⟨eq,x,h,g⟩ := T.common_piece (L k.val) (A.source v left) (B.source v right)
  have rows : A.r = B.r := Subtype.ext eq
  apply ne
  apply Prod.ext eq
  change (C.book k A.r).piece (E k A.r) T A.a = (C.book k B.r).piece (E k B.r) T B.a
  rw [rows] at h ⊢
  exact (C.book k B.r).piece_same _ _ h g

theorem disjoint {p : List (C.Located T E k next)} (nd : (p.map key).Nodup) :
    (p.map item).Pairwise Component.apart := by
  exact List.pairwise_map.mpr
    (List.Pairwise.imp (fun h => apart h) (List.pairwise_map.mp nd))

end Located

variable [Std.IsLinearOrder X] {next : Copy P X → Option (Copy P X)}
    (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)

/-- The source addresses suffice to glue every version independently.
No target row-separation hypothesis enters this statement. -/
theorem pack_located (p : ∀ k : Fin m, List (C.Located T E k next))
    (nd : ∀ k, ((p k).map Located.key).Nodup) :
    ∃ M, ∃ out : Nat → Layer X P X M next,
      (∀ k : Fin m, Component.Represents ((p k).map Located.item) (out k.val)) ∧
      C.Packed T E out ∧ LocalLift m T.send (oldOffers L) (oldOffers out) := by
  apply C.pack_components T E _ (fun k => Located.disjoint (nd k))
  intro k A h
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp h
  exact B.stored

end Catalog

end MISR.Walk.Overlay.Cyclic

