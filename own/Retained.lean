module
public import FringeIntervals
public import ClipPending

/-! # Output as restrictions of the original Pending map

The restriction preserves all pairs on its parameter interval. In
particular the two images below are the actual imageAt predicates of
the new pending map, with no filter on the individual coordinates.
-/
@[expose] public section
namespace MISR.Walk.Marked.Charts
open Overlay Lean.Grind
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (actual : List {t // H.cell s t}) (res : Fin m)


def restrict (w : A.Key c actual res) : Pending X m L :=
  H.clip (A.Domain c actual res w) (A.domain_convex c actual res w)
    (A.domain_sub c actual res w)

theorem restrict_dom (w : A.Key c actual res) (t : X) :
    (A.restrict c actual res w).pair.dom t ↔ A.Domain c actual res w t := Iff.rfl

theorem restrict_source (w : A.Key c actual res) (x : X) :
    (A.restrict c actual res w).imageAt s j false x ↔ A.Source c actual res w x := by
  rw [restrict,H.clip_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (A.domain_iff c actual res w _).mp ht
  · rintro ⟨y,a⟩
    obtain ⟨t,rfl,rfl⟩ := (A.rel_iff c x y).mp a.1.2.1
    exact ⟨t.val,⟨t.property,a⟩,rfl⟩

theorem restrict_target (w : A.Key c actual res) (y : X) :
    (A.restrict c actual res w).imageAt s j true y ↔ A.Target c actual res w y := by
  rw [restrict,H.clip_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨_,a⟩ := ht
    exact ⟨_,a⟩
  · rintro ⟨x,a⟩
    obtain ⟨t,rfl,rfl⟩ := (A.rel_iff c x y).mp a.1.2.1
    exact ⟨t.val,⟨t.property,a⟩,rfl⟩

theorem restrict_clear (w : A.Key c actual res) :
    ∀ s', ¬ (A.restrict c actual res w).Internal s' :=
  H.clip_clear _ _ _ A.conflict (A.domain_separate c actual res w)

theorem restrict_disjoint (w : A.Key c actual res) (z : X) :
    ¬ (A.restrict c actual res w).overlap s j z := by
  rw [Pending.overlap,A.restrict_source,A.restrict_target]
  exact A.disjoint c actual res w z

/-- Each restriction is an interval submap with unchanged tips. Every
parameter, including an unlisted one, belongs to the uncut fringe. -/
def Proper (G : Pending X m L) :=
  G.FullLegs ∧ (∃ t ∈ actual, G.pair.dom t.val) ∧
  (∀ r t, G.pair.tip r t = H.pair.tip r t) ∧
  (∀ t, G.pair.dom t → ∃ h : H.cell s t, A.Fringe c actual res
    (H.coordinate j false t h) (H.coordinate j true t h)) ∧
  (∀ z, ¬ G.overlap s j z) ∧ (∀ s', ¬ G.Internal s')

theorem proper {w : A.Key c actual res} (hw : w ∈ A.restrictions c actual res) :
    A.Proper c actual res (A.restrict c actual res w) := by
  refine ⟨H.clip_full _ _ _ A.full,(A.retained_iff c actual res w).mp hw,
    fun _ _ => rfl,?_,A.restrict_disjoint c actual res w,A.restrict_clear c actual res w⟩
  intro t h
  obtain ⟨a,f⟩ := (A.restrict_dom c actual res w t).mp h
  exact ⟨a,A.member_fringe c actual res f⟩

theorem actual_dom {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    (¬ A.U c actual res x ∧ ¬ A.U c actual res y ∧ ¬ A.Cut c actual res x y) ↔
      ∃ w ∈ A.restrictions c actual res, (A.restrict c actual res w).pair.dom t.val := by
  intro x y
  refine (A.actual_iff c actual res ht).trans ?_
  constructor
  · rintro ⟨w,h,d,_⟩
    exact ⟨w,h,t.property,d⟩
  · rintro ⟨w,h,g⟩
    obtain ⟨_,a⟩ := (A.restrict_dom c actual res w _).mp g
    exact ⟨w,h,a,fun _ f => A.slice_unique c actual res f a⟩

/-- Main theorem in the old interface. The pointwise disjointness of
different domains is also for all original parameters. -/
theorem retained_fringe :
    ∃ l : List (Pending X m L), l.Nodup ∧ l.length ≤ 2*m+4 ∧
      (∀ G ∈ l, A.Proper c actual res G) ∧
      (∀ G ∈ l, ∀ D ∈ l, ∀ t, G.pair.dom t → D.pair.dom t → G = D) ∧
      ∀ t ∈ actual,
        let x := H.coordinate j false t.val t.property
        let y := H.coordinate j true t.val t.property
        (∃ G ∈ l, G.pair.dom t.val) ↔
          ¬ A.U c actual res x ∧ ¬ A.U c actual res y ∧ ¬ A.Cut c actual res x y := by
  let ks := A.restrictions c actual res
  let make := A.restrict c actual res
  obtain ⟨l,nd,lim,mem⟩ := trim (ks.map make)
  rw [List.length_map] at lim
  refine ⟨l,nd,Nat.le_trans lim (A.restrictions_spec c actual res).2.1,?_,?_,?_⟩
  · intro G h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((mem G).mp h)
    exact A.proper c actual res hw
  · intro G h D k t g d
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ((mem G).mp h)
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ((mem D).mp k)
    exact congrArg make (A.domain_unique c actual res (w:=w) (d:=v) (t:=t) g d)
  · intro t ht
    refine Iff.trans ?_ (A.actual_dom c actual res ht).symm
    constructor
    · rintro ⟨G,h,g⟩
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((mem G).mp h)
      exact ⟨w,hw,g⟩
    · rintro ⟨w,hw,g⟩
      exact ⟨make w,(mem _).mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),g⟩

end MISR.Walk.Marked.Charts
