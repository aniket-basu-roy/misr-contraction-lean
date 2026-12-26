module
public import Retained

/-! # One atom after interior and fringe processing

Reservation is a property of an individual leg of a parameter. It includes
the endpoint in the interior even when its pending partner is discarded.
The opposite reserved tip in the witnessing path can be at a different
parameter. Every piece keeps the original physical tips.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}

structure Batch (H : Pending X m L) (s : Signature m N) where
  reserve : Bool → X → Prop
  closed : ∀ r t, reserve r t → H.cell s t ∧
    ∃ (k : Fin m) (u : X) (b : Bool) (v : Fin N) (y : X),
      reserve (!r) y ∧ H.cell s y ∧ ((L k.val).rows v).cyclic = false ∧
      ((L k.val).rows v).dom u ∧ ((L k.val).rows v).tip b u = H.pair.tip r t ∧
      ((L k.val).rows v).tip (!b) u = H.pair.tip (!r) y
  pieces : List (Pending X m L)
  nodup : pieces.Nodup
  origin : ∀ G ∈ pieces, ∀ t, G.pair.dom t → H.cell s t ∧
    ∀ r, G.pair.tip r t = H.pair.tip r t ∧ ¬ reserve r t
  unique : ∀ G ∈ pieces, ∀ D ∈ pieces, ∀ t, G.pair.dom t → D.pair.dom t → G = D
  clear : ∀ G ∈ pieces, ∀ s', ¬ G.Internal s'

end MISR.Walk.Overlay
