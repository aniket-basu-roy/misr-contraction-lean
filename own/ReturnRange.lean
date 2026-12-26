module
public import RangeInterval
public import Conflict

/-!
# Two inverse addresses on a returning atom

The primitive coordinate belongs to a path strip of a witnessing version.
Both ranges keep the exact endpoints of the original pending map.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
    {H : Pending D m L} {s : Signature m N} {j : Fin m}

def overlap (H : Pending D m L) (s : Signature m N) (j : Fin m) (u : U) : Prop :=
  H.imageAt s j false u ∧ H.imageAt s j true u

theorem at_leg {u : U} (hu : H.overlap s j u) (r : Bool) : H.imageAt s j r u := by
  cases r
  · exact hu.1
  · exact hu.2

theorem overlap_convex [Std.IsLinearOrder D] [Std.IsLinearOrder Y]
    (full : H.FullLegs) (s : Signature m N) (j : Fin m) : ConvexI (H.overlap s j) := by
  intro x y z a b xy yz
  exact ⟨H.imageAt_convex full s j false a.1 b.1 xy yz,
    H.imageAt_convex full s j true a.2 b.2 xy yz⟩

theorem conflict_iff (H : Pending D m L) (s : Signature m N) (j : Fin m) :
    H.InternalAt s j ↔ (s j false).1 = (s j true).1 ∧
      (s j true).2 = !(s j false).2 ∧ ∃ u, H.overlap s j u := by
  rw [H.internalAt_iff]
  constructor
  · rintro ⟨e,b,x,y,hx,hy,q⟩
    exact ⟨e,b,_,⟨x,hx,rfl⟩,⟨y,hy,q.symm⟩⟩
  · rintro ⟨e,b,u,⟨x,hx,ax⟩,⟨y,hy,ay⟩⟩
    exact ⟨e,b,x,y,hx,hy,ax.trans ay.symm⟩

theorem coordinate_congr (j : Fin m) (r : Bool) {x y : D}
    (hx : H.cell s x) (hy : H.cell s y) (e : x = y) :
    H.coordinate j r x hx = H.coordinate j r y hy := by subst y; rfl

namespace InternalAt
variable (R : H.InternalAt s j)

/-- Blocks needs a total function. Outside the range the fallback comes
from the conflict. All inverse laws have an explicit domain restriction. -/
noncomputable def addr (R : H.InternalAt s j) (r : Bool) (u : U) : D := by
  classical
  exact if h : H.imageAt s j r u then Classical.choose h
    else Classical.choose ((H.internalAt_iff s j).mp R).2.2

theorem addr_spec (r : Bool) {u : U} (hu : H.imageAt s j r u) :
    ∃ h : H.cell s (R.addr r u), H.coordinate j r (R.addr r u) h = u := by
  classical
  unfold addr
  rw [dite_eq_left hu]
  exact Classical.choose_spec hu

theorem addr_of_coordinate (r : Bool) {x : D} (hx : H.cell s x) :
    R.addr r (H.coordinate j r x hx) = x := by
  obtain ⟨h,e⟩ := R.addr_spec r ⟨x,hx,rfl⟩
  exact H.coordinate_inj j r h hx e

theorem addr_inj (r : Bool) {u v : U} (hu : H.imageAt s j r u) (hv : H.imageAt s j r v)
    (e : R.addr r u = R.addr r v) : u = v := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  rw [R.addr_of_coordinate r hx,R.addr_of_coordinate r hy] at e
  exact coordinate_congr j r hx hy e

theorem inside {u : U} (hu : H.overlap s j u) (r : Bool) :
    H.cell s (R.addr r u) := (R.addr_spec r (at_leg hu r)).choose

theorem recover {u : U} (hu : H.overlap s j u) (r : Bool) :
    H.coordinate j r (R.addr r u) (R.inside hu r) = u :=
  (R.addr_spec r (at_leg hu r)).choose_spec

theorem live {u : U} (hu : H.overlap s j u) :
    ((L j.val).rows (s j false).1).dom u :=
  ((H.imageAt_iff s j false u).mp hu.1).1

include R in
theorem slot (r : Bool) :
    s j r = ((s j false).1,legAt (s j false).2 r) := by
  obtain ⟨a,b,_⟩ := (H.conflict_iff s j).mp R
  cases r
  · rfl
  · exact Prod.ext a.symm b

theorem agree {u : U} (hu : H.overlap s j u) (r : Bool) :
    H.pair.tip r (R.addr r u) =
      ((L j.val).rows (s j false).1).tip (legAt (s j false).2 r) u := by
  have e : ((L j.val).rows (s j r).1).tip (s j r).2
      (H.coordinate j r (R.addr r u) (R.inside hu r)) = H.pair.tip r (R.addr r u) :=
    (Classical.choose_spec (H.incident (R.inside hu r) j r)).2.1
  rw [R.recover hu r,R.slot r] at e
  exact e.symm

theorem unique {u : U} (hu : H.overlap s j u) (r : Bool) {x : D} (hx : H.cell s x)
    (eq : H.pair.tip r x =
      ((L j.val).rows (s j false).1).tip (legAt (s j false).2 r) u) :
    x = R.addr r u :=
  H.pair.inject r _ _ hx.1 (R.inside hu r).1
    (congrArg (fun t : Copy P Y => t.1.2) (eq.trans (R.agree hu r).symm))

/- Placement in the overlap is necessary as well as sufficient. -/
include R in
theorem overlap_iff (u : U) :
    H.overlap s j u ↔ ((L j.val).rows (s j false).1).dom u ∧
      ∀ r, ∃ x, H.cell s x ∧ H.pair.tip r x =
        ((L j.val).rows (s j false).1).tip (legAt (s j false).2 r) u := by
  constructor
  · intro h
    exact ⟨live h,fun r => ⟨_,R.inside h r,R.agree h r⟩⟩
  · rintro ⟨d,h⟩
    have leg (r : Bool) : H.imageAt s j r u := by
      obtain ⟨x,hx,e⟩ := h r
      exact ⟨x,hx,(H.identify_tip hx j r d e.symm).2⟩
    exact ⟨leg false,leg true⟩

/-- The first argument names the source leg. Inversion swaps legs. -/
noncomputable def rho (R : H.InternalAt s j) (r : Bool) (u : U) : U := by
  classical
  exact if h : H.imageAt s j r u then
    H.coordinate j (!r) (R.addr r u) (R.addr_spec r h).choose else u

theorem rho_coordinate (r : Bool) {x : D} (hx : H.cell s x) :
    R.rho r (H.coordinate j r x hx) = H.coordinate j (!r) x hx := by
  classical
  have hi : H.imageAt s j r (H.coordinate j r x hx) := ⟨x,hx,rfl⟩
  unfold rho
  rw [dite_eq_left hi]
  exact coordinate_congr j (!r) _ hx (R.addr_of_coordinate r hx)

theorem rho_image (r : Bool) {u : U} (hu : H.imageAt s j r u) :
    H.imageAt s j (!r) (R.rho r u) := by
  obtain ⟨x,hx,rfl⟩ := hu
  exact ⟨x,hx,(R.rho_coordinate r hx).symm⟩

theorem rho_reverse (r : Bool) {u : U} (hu : H.imageAt s j r u) :
    R.rho (!r) (R.rho r u) = u := by
  obtain ⟨x,hx,rfl⟩ := hu
  rw [R.rho_coordinate r hx,R.rho_coordinate (!r) hx,Bool.not_not]

theorem rho_iff (r : Bool) {u v : U} (hu : H.imageAt s j r u)
    (hv : H.imageAt s j (!r) v) :
    R.rho r u = v ↔ R.addr r u = R.addr (!r) v := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  rw [R.rho_coordinate r hx,R.addr_of_coordinate r hx,R.addr_of_coordinate (!r) hy]
  exact ⟨H.coordinate_inj j (!r) hx hy,coordinate_congr j (!r) hx hy⟩

theorem fixed_iff {u : U} (hu : H.overlap s j u) :
    R.rho false u = u ↔ R.addr false u = R.addr true u :=
  R.rho_iff false hu.1 hu.2

end InternalAt
end MISR.Walk.Overlay.Pending
