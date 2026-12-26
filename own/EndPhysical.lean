module
public import EndExact
public import EndFiberPiece
public import EndCatalog
public import EndBatchApart

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
open EndFiber
variable [LE X] [LT X] {N m i : Nat} {mate next : Copy P X → Option (Copy P X)}
    {T : Transfer P X} {V : X → Prop} {R : ReturnMap X}
    (G : Layer X P X N mate) (s : Fin N) (D : Book m i (G.rows s))
    (F : Data T (G.rows s) V next) (graph : D.Graph R false)
    (matched : ∀ e, D.turn e → mate e.1 = some e.2)
    (carry : CarriedMate T mate next)

namespace EndFiber.Data

omit [LT X] in
theorem from_source {v : P × X} (cv : (F.layer G s).covered v) :
    T.fromPiece (G.rows s) V v := by
  obtain ⟨a,j,x,h,hx,rfl⟩ := cv
  have le : j ≤ F.depth (side a) := h
  refine ⟨_,_,?_,F.arrive (side a) hx le,rfl⟩
  exact ⟨x,origin _ (side a) j,hx,origin_le _ _ (Nat.le_trans le (F.depth_le _)),
    F.inside _ hx,(origin_vertex _ _ _ _).symm⟩

/-- The only crossing links introduced by the splice are transported
old matching edges. Both legs are oriented inward. -/
noncomputable def splice : EndPair (F.layer G s) V R where
  cv := F.convex
  idx := slot
  inj r q e := by simpa only [side_slot] using congrArg side e
  onto i := ⟨side i,slot_side i⟩
  dom := F.dom G s
  cross x h := by
    have a := F.tip G s false h.2.1
    have b := F.tip G s true h.2.2
    exact ⟨carry _ _ _ _ (matched _ (graph.forward h.1)) a b,
      carry _ _ _ _ (matched _ (graph.backward h.1)) b a⟩

variable [Std.IsLinearOrder X]

omit [Std.IsLinearOrder X] in
theorem join_image (z w : Copy P X) :
    (F.splice G s D graph matched carry).joinEdge z w ↔
      T.image (fun e => D.turn e ∧ D.Arc V e) (z,w) := by
  constructor
  · rintro ⟨x,h,u⟩
    have a := F.tip G s false h.2.1
    have b := F.tip G s true h.2.2
    rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(_, _),(graph.arc_iff V _).mpr ⟨x,h,.inl rfl⟩,a,b⟩
    · exact ⟨(_, _),(graph.arc_iff V _).mpr ⟨x,h,.inr rfl⟩,b,a⟩
  · rintro ⟨e,ret,h1,h2⟩
    obtain ⟨x,h,left|right⟩ := (graph.arc_iff V e).mp ret
    · subst e
      exact ⟨x,h,.inl ⟨Option.some.inj (h1.symm.trans (F.tip G s false h.2.1)),
        Option.some.inj (h2.symm.trans (F.tip G s true h.2.2))⟩⟩
    · subst e
      exact ⟨x,h,.inr ⟨Option.some.inj (h1.symm.trans (F.tip G s true h.2.2)),
        Option.some.inj (h2.symm.trans (F.tip G s false h.2.1))⟩⟩

theorem physical_edges (z w : Copy P X) :
    (F.splice G s D graph matched carry).layer.Primitive z w ↔
      (F.layer G s).Primitive z w ∨ T.image (fun e => D.turn e ∧ D.Arc V e) (z,w) := by
  rw [EndPair.exact_edges,F.join_image G s D graph matched carry]

theorem sound {z w : Copy P X}
    (h : (F.splice G s D graph matched carry).layer.Primitive z w) :
    T.image (D.Arc V) (z,w) := by
  rcases (F.physical_edges G s D graph matched carry z w).mp h with ⟨j,x,hx,e⟩|⟨e,g,sent⟩
  · obtain ⟨a,old,b⟩ := F.edge (side j) hx e
    exact ⟨a,.inl old,b⟩
  · exact ⟨e,g.2,sent⟩

end EndFiber.Data

end MISR.Walk.Overlay.Cyclic

