module
public import FringeCover

/-! # Adjacent cells without a marking hypothesis

When both coordinates are owned by emitted cells, any return between
them either traverses a cut or uses one internal boundary of a block.
The calculation includes all auxiliary points and either orientation.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Opened

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {T : Auto X} {M : List X} {c : Complete X} {p k : Nat} {x y : X}

theorem grid_convex (G : Grid X) (i : Nat) : ConvexI (G.Own i) := by
  intro x y z a b h l
  exact ⟨Std.not_lt.mpr (Std.le_trans (Std.not_lt.mp a.1) h), Std.lt_of_le_of_lt l b.2⟩

theorem Charged.symm (a : Charged T M c p k x y) : Charged T M c p k y x := by
  obtain ⟨C,i,h,r,e⟩ := a
  exact ⟨C,i,h,r,e.symm⟩

namespace Block
variable (B : Block T M c p k)

/-- Indices in the physical witness order. -/
def src (i : Nat) := if B.part.dir then i+1 else i

def dst (i : Nat) := if B.part.dir then i else i+1

def Straddles (i : Nat) (x y : X) :=
  B.grid.Own (B.src i) x ∧ B.grid.Own (B.dst i) y

theorem internal {i : Nat} (h : i+1 < B.cut.width) :
    B.src i < B.cut.width ∧ B.dst i < B.cut.width := by
  unfold src dst
  split <;> omega

theorem src_inj {i j : Nat} (h : B.src i = B.src j) : i = j := by
  unfold src at h
  split at h <;> omega

theorem distinct (i : Nat) : B.src i ≠ B.dst i := by
  unfold src dst
  split <;> omega

/-- The points may come from two different returns, even two auxiliary ones. -/
theorem separate {i : Nat} {u v : X} (a : B.Straddles i x y) (b : B.Straddles i u v) :
    x ≠ v := by
  rintro rfl
  exact B.distinct i (B.grid.owner_unique a.1 b.2)

theorem same_uncut (hk : k < p) {i : Nat} (hi : i+1 < B.cut.width) (a : B.Straddles i x y) :
    ¬ Charged T M c p k x y := by
  intro cut
  obtain ⟨d,e,⟨u,hu,du⟩,⟨v,hv,ev⟩,ne⟩ := cut.separated hk
  have g := B.internal hi
  exact ne ((d.disjoint B hu g.1 du a.1).trans (B.disjoint e g.2 hv a.2 ev))

/-- Step in the infinite grid. The independently provided owner of y
certifies that the next index lies in the finite prefix. -/
theorem next_or_cut (D : Block T M c p k) {i j : Nat}
    (hi : i < B.cut.width) (hj : j < D.cut.width)
    (hx : B.grid.Own i x) (hy : D.grid.Own j y) (step : B.grid.f x = y) :
    (i+1 < B.cut.width ∧ B.grid.Own (i+1) y) ∨ Charged T M c p k x y := by
  have own := (B.grid.own_step i x).mpr hx
  rw [step] at own
  by_cases before : i+1 < B.cut.width
  · exact Or.inl ⟨before,own⟩
  have next : B.part.grid.Own (B.cut.lo+i+1) y := (B.own (i+1) y).mp own
  obtain ⟨same,atY⟩ := B.part.disjoint D.part next ((D.own j y).mp hy)
  have below : B.cut.lo+i+1 < B.part.count c := by
    rw [atY,same]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) D.cut.bound
  refine Or.inr ⟨B.part,B.cut.lo+i,below,?_,Or.inl ⟨(B.own i x).mp hx,next⟩⟩
  have e : B.cut.lo+i+1 = B.cut.lo+B.cut.width := by omega
  rw [e]
  exact B.cut.right.resolve_left (by omega)

/-- Both endpoints are in emitted cells. Neither has to be a mark. -/
theorem uncut_step (D : Block T M c p k) {i j : Nat}
    (hi : i < B.cut.width) (hj : j < D.cut.width)
    (hx : B.grid.Own i x) (hy : D.grid.Own j y)
    (step : T.map false x = y) (safe : ¬ Charged T M c p k x y) :
    ∃ (F : Block T M c p k) (l : Nat), l+1 < F.cut.width ∧ F.Straddles l x y := by
  rcases Std.lt_trichotomy x y with lt|eq|gt
  · have m : T.Moves false x := by unfold Auto.Moves; rwa [step]
    have d := T.moves_unique (T.together_right (B.part.member ((B.own i x).mp hx))) m
    have f : B.grid.f x = y := by
      change T.map B.part.dir x = y
      rwa [d]
    obtain ⟨h,u⟩ := (B.next_or_cut D hi hj hx hy f).resolve_right safe
    refine ⟨B,i,h,?_⟩
    simpa only [Straddles,src,dst,d,Bool.false_eq_true,ite_false] using And.intro hx u
  · exact False.elim (B.part.fixed_out (step.trans eq.symm) _ ((B.own i x).mp hx))
  · have back : T.map true y = x := (congrArg (T.map true) step.symm).trans (T.inv false x)
    have m : T.Moves true y := by unfold Auto.Moves; rwa [back]
    have d := T.moves_unique (T.together_right (D.part.member ((D.own j y).mp hy))) m
    have f : D.grid.f y = x := by
      change T.map D.part.dir y = x
      rwa [d]
    obtain ⟨h,u⟩ := (D.next_or_cut B hj hi hy hx f).resolve_right (fun a => safe a.symm)
    refine ⟨D,j,h,?_⟩
    simpa only [Straddles,src,dst,d,ite_true] using And.intro u hy

end Block
end MISR.Walk.Marked
