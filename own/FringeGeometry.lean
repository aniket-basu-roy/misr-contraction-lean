module
public import EndpointStep
public import BoundaryLift

/-! # All fringe returns before discarding empty restrictions

The endpoint steps and the overlap give ownership even for an unmarked
coordinate. If both ends are outside U, an uncut pair must cross an
internal boundary of a single incomplete block.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind

/-- Three pairwise intersecting intervals on a line have a common point.
A median of the three witnesses works for arbitrary endpoint types. -/
theorem meet_three {X : Type} [LE X] [Std.IsLinearOrder X] {I J B : X → Prop}
    (a : ConvexI I) (b : ConvexI J) (d : ConvexI B)
    {x y z : X} (ix : I x) (bx : B x) (jy : J y) (by' : B y) (iz : I z) (jz : J z) :
    ∃ w, B w ∧ I w ∧ J w := by
  rcases Std.le_total (a:=x) (b:=y) with xy|yx
  · rcases Std.le_total (a:=z) (b:=x) with zx|xz
    · exact ⟨x,bx,ix,b jz jy zx xy⟩
    rcases Std.le_total (a:=y) (b:=z) with yz|zy
    · exact ⟨y,by',a ix iz xy yz,jy⟩
    · exact ⟨z,d bx by' xz zy,iz,jz⟩
  · rcases Std.le_total (a:=z) (b:=y) with zy|yz
    · exact ⟨y,by',a iz ix zy yx,jy⟩
    rcases Std.le_total (a:=x) (b:=z) with xz|zx
    · exact ⟨x,bx,ix,b jy jz yx xz⟩
    · exact ⟨z,d by' bx yz zx,iz,jz⟩

namespace Charts
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (actual : List {t // H.cell s t}) (res : Fin m)


abbrev Moving := Block (A.line c) (A.marks c actual) c m res.val
abbrev Boundary := A.Moving c actual res × Nat

def Outside (x : X) := (H.imageAt s j false x ∨ H.imageAt s j true x) ∧ ¬ A.U c actual res x

theorem fringe_cover :
    ∃ l : List (Cell (A.line c) (A.marks c actual) c), l.length ≤ 2*m+4 ∧
      ∀ x, A.Outside c actual res x → ∃ E ∈ l, E.owns x := by
  obtain ⟨d,p,f⟩ := A.delta_cover c actual
  obtain ⟨o,q,g⟩ := A.overlap_cover c actual res
  refine ⟨o ++ d,by rw [List.length_append]; omega,?_⟩
  rintro x ⟨dom,out⟩
  by_cases h : H.overlap s j x
  · obtain ⟨E,b,u⟩ := g x h out
    exact ⟨E,List.mem_append_left _ b,u⟩
  · have diff : H.imageAt s j false x ∧ ¬ H.imageAt s j true x ∨
        H.imageAt s j true x ∧ ¬ H.imageAt s j false x :=
      dom.imp (fun ix => ⟨ix,fun a => h ⟨ix,a⟩⟩) (fun jy => ⟨jy,fun a => h ⟨a,jy⟩⟩)
    obtain ⟨E,b,u⟩ := f x diff
    exact ⟨E,List.mem_append_right _ b,u⟩

theorem outside_owned {x : X} (h : A.Outside c actual res x) :
    ∃ B, (A.candidates c actual res).carrier B x := by
  obtain ⟨_,_,all⟩ := A.fringe_cover c actual res
  obtain ⟨E,_,a⟩ := all x h
  obtain ⟨B,i,hi,_,_,e⟩ := Block.cover (Nat.zero_lt_of_lt res.isLt) res.isLt
    E.part E.idx.isLt
  exact ⟨B,i,hi,(e x).mpr a⟩

/-- Exact graph, restricted to the original source domain. -/
def Rel (x y : X) := H.imageAt s j false x ∧ (A.line c).map false x = y

theorem rel_iff (x y : X) :
    A.Rel c x y ↔ ∃ t : {t // H.cell s t}, H.coordinate j false t.val t.property = x ∧
      H.coordinate j true t.val t.property = y := by
  constructor
  · rintro ⟨⟨u,h,rfl⟩,e⟩
    exact ⟨⟨u,h⟩,rfl,(A.actual_step c ⟨u,h⟩).symm.trans e⟩
  · rintro ⟨t,rfl,rfl⟩
    exact ⟨⟨t.val,t.property,rfl⟩,A.actual_step c t⟩

theorem target {x y : X} (h : A.Rel c x y) : H.imageAt s j true y := by
  obtain ⟨t,_,rfl⟩ := (A.rel_iff c x y).mp h
  exact ⟨t.val,t.property,rfl⟩

def Fringe (x y : X) := A.Rel c x y ∧ ¬ A.U c actual res x ∧ ¬ A.U c actual res y ∧
    ¬ A.Cut c actual res x y

def Eligible (e : A.Boundary c actual res) :=
  A.Incomplete c actual res (.inl e.1) ∧ e.2+1 < e.1.cut.width

def Across (e : A.Boundary c actual res) (x y : X) :=
  A.Eligible c actual res e ∧ A.Rel c x y ∧ e.1.Straddles e.2 x y

theorem fringe_iff (x y : X) :
    A.Fringe c actual res x y ↔ ∃ e, A.Across c actual res e x y := by
  let Q := A.common c actual res
  constructor
  · rintro ⟨pair,outx,outy,safe⟩
    have jy := A.target c pair
    obtain ⟨B,i,hi,hx⟩ := A.outside_owned c actual res ⟨Or.inl pair.1,outx⟩
    obtain ⟨D,k,hk,hy⟩ := A.outside_owned c actual res ⟨Or.inr jy,outy⟩
    obtain ⟨F,l,hl,a⟩ := B.uncut_step D hi hk hx hy pair.2 safe
    have bx : Q.owns (.inl F) x := ⟨_,(F.internal hl).1,a.1⟩
    have by' : Q.owns (.inl F) y := ⟨_,(F.internal hl).2,a.2⟩
    obtain ⟨_,_,z,iz,jz⟩ := (H.conflict_iff s j).mp A.conflict
    have meet := meet_three (H.imageAt_convex A.full s j false)
      (H.imageAt_convex A.full s j true) (Q.convex (.inl F)) pair.1 bx jy by' iz jz
    have inc : A.Incomplete c actual res (.inl F) :=
      ⟨meet,fun h => outx ⟨.inl F,h,bx⟩⟩
    exact ⟨(F,l),⟨inc,hl⟩,pair,a⟩
  · rintro ⟨⟨B,i⟩,⟨inc,hi⟩,pair,a⟩
    have bx : Q.owns (.inl B) x := ⟨_,(B.internal hi).1,a.1⟩
    have by' : Q.owns (.inl B) y := ⟨_,(B.internal hi).2,a.2⟩
    exact ⟨pair,fun ux => inc.2 ((Q.U_iff bx).mp ux),
      fun uy => inc.2 ((Q.U_iff by').mp uy),B.same_uncut res.isLt hi a⟩

theorem across_unique {e d : A.Boundary c actual res} {x y v : X}
    (a : A.Across c actual res e x y) (b : A.Across c actual res d x v) : e = d := by
  obtain ⟨B,i⟩ := e
  obtain ⟨D,k⟩ := d
  have eq := B.disjoint D (B.internal a.1.2).1 (D.internal b.1.2).1 a.2.2.1 b.2.2.1
  subst D
  exact Prod.ext rfl (B.src_inj (B.grid.owner_unique a.2.2.1 b.2.2.1))

theorem across_disjoint {e : A.Boundary c actual res} {x y u v : X}
    (a : A.Across c actual res e x y) (b : A.Across c actual res e u v) : x ≠ v :=
  e.1.separate a.2.2 b.2.2

end Charts
end MISR.Walk.Marked
