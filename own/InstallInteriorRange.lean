module
public import InstallInteriorChart

/-!
# The old parameter sets removed in an interior operation

In a maximizing version the two reservations remove the very same
interval of the very same old list. There is a separate statement on
physical paths, with no need to identify the orientation of the chart.
In a shorter version there is no sharing by distinct physical tips.
-/
@[expose] public section
namespace MISR.Walk.Marked.Treatment
open Overlay Lean.Grind
variable {X P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    (D : Treatment H s) (c : Complete X) (res : Fin m)
    {r : Bool} {t : X} {k : Fin m}

def reserveRange (k : Fin m) (r : Bool) (u : X) : Prop :=
  ∃ t, (D.localBatch c res).reserve r t ∧ H.rowEval s k r t = u

theorem range_convex (k : Fin m) (r : Bool) : ConvexI (D.reserveRange c res k r) := by
  intro a b d ha hd ab bd
  have full : H.FullLegs := by
    obtain ⟨_,h,_⟩ := ha
    exact D.full_of_reserve c res h
  let V := (D.localBatch c res).reserve r
  let sub : ∀ t, V t → H.cell s t := fun t h => ((D.localBatch c res).closed r t h).1
  exact (H.rowChart V (D.reserve_convex c res r) sub full k r).full ha hd ab bd

theorem range_other (hk : H.InternalAt s k) {u : X} (h : D.reserveRange c res k r u) :
    D.reserveRange c res k (!r) u := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨y,hy,ac⟩ := D.max_across c res hk ht
  obtain ⟨p,w,b,_,hw,e,f⟩ := ac
  have a := ((D.localBatch c res).closed r t ht).1
  have d := ((D.localBatch c res).closed (!r) y hy).1
  refine ⟨y,hy,?_⟩
  rw [H.rowEval_eq k r a,H.rowEval_eq k (!r) d]
  exact (H.identify_tip d k (!r) hw f).2.trans (H.identify_tip a k r hw e).2.symm

theorem same_range (hk : H.InternalAt s k) :
    (s k false).1 = (s k true).1 ∧ (s k true).2 = !(s k false).2 ∧
    D.reserveRange c res k false = D.reserveRange c res k true ∧
    ConvexI (D.reserveRange c res k false) := by
  obtain ⟨a,b,_⟩ := (H.conflict_iff s k).mp hk
  exact ⟨a,b,funext fun _ => propext ⟨D.range_other c res (r:=false) hk,
    D.range_other c res (r:=true) hk⟩,D.range_convex c res k false⟩

theorem path_other (hk : H.InternalAt s k) {z : Copy P X}
    (h : ∃ t, (D.localBatch c res).reserve r t ∧ (L k.val).Together (H.pair.tip r t) z) :
    ∃ u, (D.localBatch c res).reserve (!r) u ∧ (L k.val).Together (H.pair.tip (!r) u) z := by
  obtain ⟨t,ht,here⟩ := h
  obtain ⟨u,hu,ac⟩ := D.max_across c res hk ht
  exact ⟨u,hu,ac.symm.together.trans here⟩

theorem same_paths (hk : H.InternalAt s k) (z : Copy P X) :
    (∃ t, (D.localBatch c res).reserve false t ∧ (L k.val).Together (H.pair.tip false t) z) ↔
    (∃ t, (D.localBatch c res).reserve true t ∧ (L k.val).Together (H.pair.tip true t) z) :=
  ⟨D.path_other c res (r:=false) hk,D.path_other c res (r:=true) hk⟩

theorem old_separation (hk : ¬ H.InternalAt s k)
    (ht : (D.localBatch c res).reserve r t) {q : Bool} {u : X}
    (hu : (D.localBatch c res).reserve q u)
    (eq : (L k.val).Together (H.pair.tip r t) (H.pair.tip q u)) :
    H.pair.tip r t = H.pair.tip q u := by
  have a := ((D.localBatch c res).closed r t ht).1
  have b := ((D.localBatch c res).closed q u hu).1
  rcases (Layer.Together.iff_ends (a.2 k r) (b.2 k q)).mp eq with h|h
  · exact h
  · exact False.elim (D.short_no_free c res hk ht h (H.free u b.1 q))

/-- The reservation recovered in the witness version is exactly U. -/
theorem witness_range {j : Fin m} (A : Charts H s j) (ts : List {t // H.cell s t})
    (r : Bool) : (Treatment.returning j A ts).reserveRange c res j r = A.U c ts res := by
  funext x
  apply propext
  constructor
  · rintro ⟨t,⟨ht,hx⟩,rfl⟩
    rw [H.rowEval_eq j r ht]
    exact hx
  · intro hu
    have hu' := A.U_subset c ts res hu
    have h := A.conflict.inside hu' r
    have recovery := A.conflict.recover hu' r
    refine ⟨_,⟨h,?_⟩,(H.rowEval_eq j r h).trans recovery⟩
    rw [recovery]
    exact hu

end MISR.Walk.Marked.Treatment

