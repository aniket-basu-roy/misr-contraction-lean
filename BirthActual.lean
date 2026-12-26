module
public import CutExact
public import Lax610153Proofs.KeepTeeth
public import Lax610153Proofs.FreshEvents
@[expose] public section

/-! An actual directed pair is the high and low event of a single tooth.
The geometric retention and birth steps use Kisfaludi-Bak's
`keep_required` and `eligible_event`. The panel uniqueness argument
adapts the layout argument in Lax610153Proofs.MissCount to a Source. -/

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Sweeps Lax610153.Required
open Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement Lax610153.Update
open Lax610153.Spines Lax610153.Combs Lax610153.Deletions Lax610153Proofs
open Lax610153.Versions (Record Progress)
open Lax610153.StripFamily (Ready protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {m s d z : ℕ} {r : Record A m s} {u : Record T m s}
    {ι : Type} {S : ι → Segment} {w t : State ι} {j : Rod}
    {R V : Ranges} {e f : Tick × Tick} {P : Lax610153.Walks.System}
    {M : Family s}

def ActualEdge (A : Source B) (R : Ranges) (j : Rod) (e : Tick × Tick) : Prop :=
  represented A R (fun a b => a = e.1 ∧ b = e.2) j

theorem represented_iff_actual :
    represented A R P j ↔ ∃ e, ActualEdge A R j e ∧ P e.1 e.2 := by
  constructor
  · rintro ⟨i,hi,lab,C,hc,Q,hq,v,hv,a,ha,ev,ea,h⟩
    exact ⟨(_, _),⟨i,hi,lab,C,hc,Q,hq,v,hv,a,ha,ev,ea,rfl,rfl⟩,h⟩
  · rintro ⟨e,⟨i,hi,lab,C,hc,Q,hq,v,hv,a,ha,ev,ea,h,k⟩,p⟩
    exact ⟨i,hi,lab,C,hc,Q,hq,v,hv,a,ha,ev,ea,by rw [h,k]; exact p⟩

private theorem event_eq {C Q : Set Cell} {v a : Stroke} {i : Rod}
    (hc : C ∈ A.U) (hq : Q ∈ A.U) (hv : v ∈ carried A.M A.E C)
    (ha : a ∈ carried A.M A.E Q) (h : v.tip = a.tip) :
    eventCopy A R C i v = eventCopy A R Q i a := by
  have eq := (drawn_info A.plan.done.1).2.2 hv.1 ha.1 h
  subst a
  obtain ⟨hw,off,x,bx,hx⟩ := hv
  obtain ⟨_,_,y,hy,ky⟩ := ha
  have tipC := hx.1 (tip_in_arm v.tip (arm_base_inside A.plan hw off bx))
  have tipQ := ky.1 (tip_in_arm v.tip (arm_base_inside A.plan hw off hy))
  have same : C = Q := by
    by_contra ne
    exact Set.disjoint_left.mp (A.apart hc hq ne) tipC tipQ
  rw [same]

/-- A rod determines its two physical copies before any choice of version. -/
theorem ActualEdge.unique (a : ActualEdge A R j e) (b : ActualEdge A R j f) : e = f := by
  obtain ⟨i,hi,lab,C,hc,Q,hq,v,hv,x,hx,ev,ex,h,k⟩ := a
  obtain ⟨l,hl,lab',D,hd,U,hu,y,hy,z,hz,ey,ez,h',k'⟩ := b
  have il := A.plan.spines.labels hi hl (lab.trans lab'.symm)
  subst l
  exact Prod.ext (h.symm.trans ((event_eq hc hd hv hy (ev.trans ey.symm)).trans h'))
    (k.symm.trans ((event_eq hq hu hx hz (ex.trans ez.symm)).trans k'))

theorem ActualEdge.represented_iff (a : ActualEdge A R j e) :
    represented A R P j ↔ P e.1 e.2 := by
  rw [represented_iff_actual]
  constructor
  · rintro ⟨f,b,p⟩
    rw [a.unique b]
    exact p
  · exact fun p => ⟨e,a,p⟩

/-- Existence and uniqueness in the actual event encoding do not require a
choice of priority. The panel relation transports both endpoint copies. -/
theorem ActualEdge.transfer (a : ActualEdge A R j e)
    (step : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (bd : Bounded G H J K R V) :
    ∃ f, ActualEdge T V j f ∧ Sent (fromChange bd).send e f := by
  have h := keep_required (V := V) step keep marks a ok
  obtain ⟨f,hf,x,y,fx,fy,hx,hy⟩ := represented_iff_actual.mp h
  subst x y
  exact ⟨f,hf,(change_iff bd _ _).mpr fx,(change_iff bd _ _).mpr fy⟩

theorem sent_moved_iff (bd : Bounded G H J K R V)
    (c : Sent (fromChange bd).send e f) :
    moved (change G J R V) P f.1 f.2 ↔ P e.1 e.2 := by
  have x := (change_iff bd _ _).mp c.1
  have y := (change_iff bd _ _).mp c.2
  constructor
  · rintro ⟨a,b,ha,hb,p⟩
    rw [← bd.transfer.2 _ _ _ ha x,← bd.transfer.2 _ _ _ hb y]
    exact p
  · exact fun p => ⟨_,_,x,y,p⟩

theorem sent_carried (bd : Bounded G H J K R V)
    (c : Sent (fromChange bd).send e f) :
    Carries (fromChange bd).send [e] [f] ∧
    Carries (fromChange bd).send [e.swap] [f.swap] :=
  ⟨⟨c.1,c.2,True.intro⟩,⟨c.2,c.1,True.intro⟩⟩

/-- A fresh directed pair of copies belongs to the common pairing. -/
theorem actual_birth [DecidableEq ι] (pr : Progress w t G H J K r u)
    (prev : Recorded S B w A.D) (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((w.free : Set ι) \ (t.free : Set ι)))
    (step : GeometricStep S t d G T H J K) (elig : j ∈ eligible A T) :
    ∃ f, ActualEdge T u.R j f ∧ fresh G H K u.R f.1 f.2 ∧ u.P f.1 f.2 := by
  obtain ⟨f,af,hf⟩ := represented_iff_actual.mp
    (eligible_event prev keep marks teeth step u.R j elig)
  exact ⟨f,af,hf,af.represented_iff.mp (pr.events j elig)⟩

theorem protected_sub_common (rd : Ready r M z) (h : protectedPairs M e.1 e.2) :
    r.P e.1 e.2 := by
  rcases h with path | ⟨C,hc,_,_,edge⟩
  · exact rd.sub _ _ path
  · exact rd.cycles.sub _ hc _ _ (edges_weaken (fun _ i => i.1) edge)

/-- Transport a single actual pair even when it is protected only in
some of the versions. The destination pair is independent of the version. -/
theorem ActualEdge.inherited [DecidableEq ι] (a : ActualEdge A r.R j e)
    (pr : Progress w t G H J K r u) (step : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (rd : Ready r M z) (h : protectedPairs M e.1 e.2) :
    ∃ f, ActualEdge T u.R j f ∧ Sent (fromChange pr.bounded).send e f ∧
      moved (change G J r.R u.R) (protectedPairs M) f.1 f.2 ∧ u.P f.1 f.2 := by
  obtain ⟨f,af,c⟩ := a.transfer step keep marks ok pr.bounded
  refine ⟨f,af,c,(sent_moved_iff pr.bounded c).mpr h,?_⟩
  rw [pr.common]
  exact Or.inl ((sent_moved_iff pr.bounded c).mpr (protected_sub_common (e := e) rd h))

/-- The same physical edge tests the protection predicate in every
version. All segment identifiers use upstream `represented` directly. -/
theorem actual_inherited_iff (a : ActualEdge A R j e) (b : ActualEdge T V j f)
    (step : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (bd : Bounded G H J K R V) :
    represented A R P j ↔ moved (change G J R V) P f.1 f.2 := by
  obtain ⟨g,bg,c⟩ := a.transfer step keep marks ok bd
  have gf := bg.unique b
  subst g
  exact a.represented_iff.trans (sent_moved_iff bd c).symm

/-- The existence criterion includes rods never accepted in any version. -/
theorem exists_unique_actual (hj : j ∈ A.D \ A.M) (ok : j ∉ discarded A) :
    ∃! e, ActualEdge A R j e := by
  obtain ⟨i,hi,lab,_⟩ := A.plan.spines.tooth j hj.1
  obtain ⟨C,hc,x,hx,ex⟩ := both_arms hj.1 hj.2 ok true
  obtain ⟨D,hd,y,hy,ey⟩ := both_arms hj.1 hj.2 ok false
  have a : ActualEdge A R j (eventCopy A R C i x,eventCopy A R D i y) :=
    ⟨i,hi,lab.symm,C,hc,D,hd,x,hx,y,hy,ex,ey,rfl,rfl⟩
  exact ⟨_,a,fun _ b => b.unique a⟩

/-- One sent pair works simultaneously for all versions. In particular
the old layer may change with the version, so the antecedent below is
pointwise and imposes no common protection requirement. -/
theorem actual_simultaneous [DecidableEq ι] (pr : Progress w t G H J K r u)
    (step : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (old : represented A r.R P j) :
    ∃ e f, ActualEdge A r.R j e ∧ P e.1 e.2 ∧ ActualEdge T u.R j f ∧
      Sent (fromChange pr.bounded).send e f ∧
      (∀ M : Family s, represented A r.R (protectedPairs M) j ↔
        moved (change G J r.R u.R) (protectedPairs M) f.1 f.2) ∧
      (∀ v, r.U v e.1 e.2 → u.U v f.1 f.2) := by
  obtain ⟨e,a,p⟩ := represented_iff_actual.mp old
  obtain ⟨f,b,c⟩ := a.transfer step keep marks ok pr.bounded
  refine ⟨e,f,a,p,b,c,fun _ => a.represented_iff.trans (sent_moved_iff pr.bounded c).symm,?_⟩
  exact fun v h => b.represented_iff.mp (pr.retained v j (a.represented_iff.mpr h) ok)

end MISR.Integration.Destination.Native
