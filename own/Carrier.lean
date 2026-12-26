module
public import Scan

/-! # Exact extents and range membership

A candidate is a positive number of consecutive half-open cells. At a
range endpoint strict comparisons in both directions distinguish equality.
-/
@[expose] public section
namespace MISR.Walk
open Opened

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

theorem Opened.Grid.initial (G : Grid X) (n : Nat) (x : X) :
    (∃ i, i < n ∧ G.Own i x) ↔ G.z 0 ≤ x ∧ x < G.z n := by
  constructor
  · rintro ⟨i,h,own⟩
    refine ⟨?_,G.below_later_mark own h⟩
    cases i with
    | zero => exact Std.not_lt.mp own.1
    | succ i =>
      exact Std.le_trans (Std.le_of_lt (G.below_later_mark (G.endpoint 0)
        (Nat.zero_lt_succ i))) (Std.not_lt.mp own.1)
  · rintro ⟨h,l⟩
    obtain ⟨k,lt,least⟩ := Marked.Auto.firstIndex (fun i => x < G.z i) ⟨n,l⟩
    have kn : k ≤ n := Nat.le_of_not_gt fun a => least n a l
    cases k with
    | zero => exact False.elim (Std.not_lt.mpr h lt)
    | succ i => exact ⟨i,kn,least i (Nat.lt_succ_self i),lt⟩

namespace Overlay.Candidates

variable {D P Y K : Type} [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer X P Y N mate}
    {H : Pending D m L} {s : Signature m N} {j : Fin m}
    (C : Candidates K H s j)

theorem extent (b : K) (x : X) :
    C.carrier b x ↔ (C.grid b).z 0 ≤ x ∧ x < (C.grid b).z (C.width b) :=
  (C.grid b).initial (C.width b) x

omit [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem begins (b : K) : C.carrier b ((C.grid b).z 0) :=
  ⟨0,C.positive b,(C.grid b).endpoint 0⟩

omit [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem carrier_unique {b d : K} {x : X} (h : C.carrier b x) (k : C.carrier d x) :
    b = d := by
  obtain ⟨_,hi,hu⟩ := h
  obtain ⟨_,hl,hv⟩ := k
  exact C.disjoint b d _ _ _ hi hl hu hv

theorem carrier_convex (b : K) : ConvexI (C.carrier b) := by
  intro x y z hx hz l r
  exact (C.extent b _).mpr ⟨Std.le_trans ((C.extent b _).mp hx).1 l,
    Std.lt_of_le_of_lt r ((C.extent b _).mp hz).2⟩

end Overlay.Candidates

namespace Marked

def Sides (e x y : X) : Prop := (x < e ↔ y < e) ∧ (e < x ↔ e < y)

theorem Sides.eq_of_end {e y : X} (h : Sides e e y) : y = e :=
  Std.le_antisymm (Std.not_lt.mp (fun l => Std.lt_irrefl (h.2.mpr l)))
    (Std.not_lt.mp (fun l => Std.lt_irrefl (h.1.mpr l)))

omit [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem Sides.swap {e x y : X} (h : Sides e x y) : Sides e y x := ⟨h.1.symm,h.2.symm⟩

theorem Ends.same {D : X → Prop} (d : Ends D) {x y : X}
    (a : Sides d.lo x y) (b : Sides d.hi x y) (dx : D x) : D y := by
  obtain ⟨l,r⟩ := d.bounds dx
  by_cases ll : d.lo < x
  · by_cases rr : x < d.hi
    · exact d.inner (a.2.mp ll) (b.1.mp rr)
    · have eq := Std.le_antisymm r (Std.not_lt.mp rr)
      subst x
      rwa [b.eq_of_end]
  · have eq := Std.le_antisymm l (Std.not_lt.mp ll)
    subst x
    rwa [a.eq_of_end]

theorem Ends.same_iff {D : X → Prop} (d : Ends D) {x y : X}
    (a : Sides d.lo x y) (b : Sides d.hi x y) : D x ↔ D y :=
  ⟨d.same a b,d.same a.swap b.swap⟩

end Marked
end MISR.Walk
