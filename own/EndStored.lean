module
public import CyclicTests

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] [LT X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}

/-- Per-version storage obligations for an individual physical component. -/
structure Catalog.StoredAt (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)
    (k : Fin m) {n : Nat} {next : Copy P X → Option (Copy P X)}
    (G : Layer X P X n next) : Prop where
  paths : ∀ s, (G.rows s).cyclic = false → ∀ t, (G.rows s).dom t →
    C.produced T E k (rowWord (matchOf next) ((G.rows s).entry t) (G.rows s).d)
  cycles : ∀ s : Live G,
    ∃ (r : Live (L k.val)) (a : X),
      let D := C.book k r
      let V := D.piece (E k r) T a
      Intact T.send ((L k.val).rows r.val) V ∧ G.cyclicWords s.val = D.keep T V

end MISR.Walk.Overlay.Cyclic

