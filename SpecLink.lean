module
public import SegmentSpec
public import GlobalFinite
@[expose] public section

/-! Equivalence of the independent mathematical statement with the actual
upstream region tree, including the point-contact convention. -/
namespace MISR.Statement
open Lax610153.Ranking Lax610153.Regions Lax610153.SegmentTrees

def Frame.pack (A : Frame) : Box ℝ := ⟨⟨A.1.1,A.2.1⟩,⟨A.1.2,A.2.2⟩⟩
def unpack (B : Box ℝ) : Frame := ((B.x.lo,B.y.lo),(B.x.hi,B.y.hi))

theorem regular_iff (P : Region) : regular P ↔ IsRegion P := by
  constructor
  · rintro ⟨k,A,h,g⟩
    exact ⟨k,fun j => Frame.pack (A j),h,g⟩
  · rintro ⟨k,B,h,g⟩
    exact ⟨k,fun j => unpack (B j),h,g⟩

theorem trees {W : ℕ} {P : Region} {V : Set Region} :
    Tree W P V ↔ RegionTree W P V := by
  constructor
  · intro h
    induction h with
    | leaf A reg budget => exact .leaf A ((regular_iff _).mp reg) budget
    | split A f g reg ne cover apart budget _ ih =>
      exact .split A f g ((regular_iff _).mp reg) ne cover apart budget ih
  · intro h
    induction h with
    | leaf A reg budget => exact .leaf A ((regular_iff _).mpr reg) budget
    | split A f g reg ne cover apart budget _ ih =>
      exact .split A f g ((regular_iff _).mpr reg) ne cover apart budget ih

def send (s : Segment) : Lax610153.Spines.Segment :=
  ⟨s.vertical,s.lo,s.hi,s.level,s.length_pos⟩
def read (s : Lax610153.Spines.Segment) : Segment :=
  ⟨s.vertical,s.lo,s.hi,s.level,s.length_pos⟩

theorem target_iff : Target ↔ MISR.Integration.RealEpsilonDissection := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,fun ε hp hu => ?_⟩
    obtain ⟨W,p,g⟩ := h ε hp hu
    refine ⟨W,p,?_⟩
    intro ι B size S V i
    obtain ⟨T,sub,keep,U,l,tr,inj,m⟩ := g (unpack B) size (read ∘ S) V
      ⟨i.inside,i.separate,i.supports⟩
    exact ⟨T,sub,keep,U,l,trees.mp tr,inj,m⟩
  · rintro ⟨C,h⟩
    refine ⟨C,fun ε hp hu => ?_⟩
    obtain ⟨W,p,g⟩ := h ε hp hu
    refine ⟨W,p,?_⟩
    intro ι A size S V i
    obtain ⟨T,sub,keep,U,l,tr,inj,m⟩ := g (Frame.pack A) size (send ∘ S) V
      ⟨i.1,i.2.1,i.2.2⟩
    exact ⟨T,sub,keep,U,l,trees.mpr tr,inj,m⟩

theorem of_finite (make : MISR.Integration.Global.FiniteInstallation) : Target :=
  target_iff.mpr (MISR.Integration.Global.real_of_finite make)

end MISR.Statement
