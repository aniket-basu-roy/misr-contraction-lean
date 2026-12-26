module
public import FringeEnds

/-! # Enumerating all fringe restrictions and filtering on actual pairs

A key consists of a boundary inside an incomplete moving block and
a rank representing both endpoint records. The list of occupied keys
already has length at most 2(m-1)+6 before the actual-pair filter.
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


theorem boundaries :
    ∃ l : List (A.Boundary c actual res), l.Nodup ∧ l.length ≤ 2*(m-1) ∧
      ∀ e, e ∈ l ↔ A.Eligible c actual res e := by
  obtain ⟨bs,_,two,all⟩ := A.incomplete_list c actual res
  let make := fun b : A.Moving c actual res =>
    (List.range (b.cut.width - 1)).map (fun i => (b,i))
  have small (b : A.Moving c actual res) : (make b).length ≤ m-1 := by
    simp only [make,List.length_map,List.length_range]
    exact Nat.sub_le_sub_right (A.size c actual res b) 1
  obtain ⟨l,nd,lim,mem⟩ := trim (bs.flatMap make)
  refine ⟨l,nd,Nat.le_trans lim (Nat.le_trans (flat_bound _ _ _ small)
    (Nat.mul_le_mul_right _ two)),?_⟩
  rintro ⟨b,i⟩
  rw [mem,List.mem_flatMap]
  constructor
  · rintro ⟨d,hd,h⟩
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
    have l' := List.mem_range.mp hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(all d).mp hd,show u+1 < d.cut.width by omega⟩
  · rintro ⟨inc,hi⟩
    change i+1 < b.cut.width at hi
    exact ⟨b,(all b).mpr inc,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩

def Base (e : A.Boundary c actual res) (x : X) := ∃ y, A.Across c actual res e x y

theorem base_unique {e d : A.Boundary c actual res} {x : X}
    (a : A.Base c actual res e x) (b : A.Base c actual res d x) : e = d := by
  obtain ⟨_,f⟩ := a
  obtain ⟨_,g⟩ := b
  exact A.across_unique c actual res f g

theorem base_convex (e : A.Boundary c actual res) : ConvexI (A.Base c actual res e) := by
  rintro x y z ⟨u,k,⟨hx,rfl⟩,ax,bx⟩ ⟨v,_,⟨hz,rfl⟩,az,bz⟩ l r
  have h := H.imageAt_convex A.full s j false hx hz l r
  exact ⟨_,k,⟨h,rfl⟩,grid_convex _ _ ax az l r,grid_convex _ _ bx bz
    (((A.line c).le false x y).mpr l) (((A.line c).le false y z).mpr r)⟩

abbrev Key := A.Boundary c actual res × Nat

/-- The entire graph on a pair of clipped pieces, without an actual test. -/
def Slice (w : A.Key c actual res) (x y : X) :=
  A.Across c actual res w.1 x y ∧ A.rank c x = w.2

def Occupied (w : A.Key c actual res) := ∃ x y, A.Slice c actual res w x y

def Retained (w : A.Key c actual res) :=
  ∃ t ∈ actual, A.Slice c actual res w
    (H.coordinate j false t.val t.property) (H.coordinate j true t.val t.property)

/-- A restriction has one interval on the original graph and never
joins parts of distinct elementary intervals on a given side. -/
theorem slice_eq {w : A.Key c actual res} {x y : X} (h : A.Slice c actual res w x y)
    (u v : X) : A.Slice c actual res w u v ↔
      A.Rel c u v ∧ w.1.1.Straddles w.1.2 u v ∧
      ∀ e ∈ A.ends c, Sides e x u ∧ Sides e y v := by
  constructor
  · rintro ⟨⟨_,a,b⟩,r⟩
    exact ⟨a,b,(A.rank_iff c h.1.2.1 a).mp (h.2.trans r.symm)⟩
  · rintro ⟨a,b,same⟩
    exact ⟨⟨h.1.1,a,b⟩,((A.rank_iff c h.1.2.1 a).mpr same).symm.trans h.2⟩

theorem member_fringe {w : A.Key c actual res} {x y : X}
    (h : A.Slice c actual res w x y) : A.Fringe c actual res x y :=
  (A.fringe_iff c actual res x y).mpr ⟨w.1,h.1⟩

theorem slice_unique {w d : A.Key c actual res} {x y v : X}
    (a : A.Slice c actual res w x y) (b : A.Slice c actual res d x v) : w = d :=
  Prod.ext (A.across_unique c actual res a.1 b.1) (a.2.symm.trans b.2)

theorem occupied_list :
    ∃ l : List (A.Key c actual res), l.Nodup ∧ l.length ≤ 2*(m-1)+6 ∧
      ∀ w, w ∈ l ↔ A.Occupied c actual res w := by
  obtain ⟨l,_,h,mem⟩ := A.boundaries c actual res
  have ok (w : A.Key c actual res) (a : A.Occupied c actual res w) :
      w.1 ∈ l ∧ ∃ x, A.Base c actual res w.1 x ∧ A.rank c x = w.2 := by
    obtain ⟨x,y,b,e⟩ := a
    exact ⟨(mem _).mpr b.1,x,⟨y,b⟩,e⟩
  obtain ⟨f,nd,lim,all⟩ := refined_count l (A.Base c actual res)
    (A.base_convex c actual res) (fun a b => A.base_unique c actual res a b)
    (A.rank c) 6 (A.rank_le c) (A.rank_mono c) (A.Occupied c actual res) ok
  exact ⟨f,nd,Nat.le_trans lim (Nat.add_le_add_right h 6),all⟩

theorem retained_list :
    ∃ l : List (A.Key c actual res), l.Nodup ∧ l.length ≤ 2*m+4 ∧
      ∀ w, w ∈ l ↔ A.Retained c actual res w := by
  classical
  obtain ⟨l,nd,lim,mem⟩ := A.occupied_list c actual res
  let keep := fun w => decide (A.Retained c actual res w)
  have pos := Nat.zero_lt_of_lt res.isLt
  refine ⟨l.filter keep,nd.filter keep,Nat.le_trans (List.length_filter_le ..) (by omega),?_⟩
  intro w
  simp only [keep,List.mem_filter,decide_eq_true_iff]
  refine ⟨And.right,fun a => ⟨(mem w).mpr ?_,a⟩⟩
  obtain ⟨t,_,g⟩ := a
  exact ⟨_,_,g⟩

noncomputable def restrictions := Classical.choose (A.retained_list c actual res)

theorem restrictions_spec :
    (A.restrictions c actual res).Nodup ∧ (A.restrictions c actual res).length ≤ 2*m+4 ∧
    ∀ w, w ∈ A.restrictions c actual res ↔ A.Retained c actual res w :=
  Classical.choose_spec (A.retained_list c actual res)

theorem all_pairs (x y : X) :
    A.Fringe c actual res x y ↔ ∃ w, A.Slice c actual res w x y := by
  constructor
  · intro h
    obtain ⟨e,d⟩ := (A.fringe_iff c actual res x y).mp h
    exact ⟨(e,A.rank c x),d,rfl⟩
  · rintro ⟨_,h⟩
    exact A.member_fringe c actual res h

/-- Each actual pair outside U that survives the numerical cut occurs
in a unique listed restriction. The converse excludes spurious pairs. -/
theorem actual_iff {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    (¬ A.U c actual res x ∧ ¬ A.U c actual res y ∧ ¬ A.Cut c actual res x y) ↔
      ∃ w ∈ A.restrictions c actual res, A.Slice c actual res w x y ∧
        ∀ d, A.Slice c actual res d x y → d = w := by
  intro x y
  constructor
  · intro g
    have h : A.Rel c x y := ⟨⟨_,t.property,rfl⟩,A.actual_step c t⟩
    obtain ⟨w,a⟩ := (A.all_pairs c actual res x y).mp ⟨h,g⟩
    exact ⟨w,((A.restrictions_spec c actual res).2.2 w).mpr ⟨t,ht,a⟩,
      a,fun _ k => A.slice_unique c actual res k a⟩
  · rintro ⟨_,_,h,_⟩
    exact (A.member_fringe c actual res h).2

theorem no_width_one (hm : m = 1) : A.restrictions c actual res = [] := by
  cases h : A.restrictions c actual res with
  | nil => rfl
  | cons w l =>
    have mbr : w ∈ A.restrictions c actual res := h.symm ▸ List.mem_cons_self
    obtain ⟨_,_,a⟩ := ((A.restrictions_spec c actual res).2.2 w).mp mbr
    have hi := a.1.1.2
    have lim : w.1.1.cut.width ≤ m := A.size c actual res w.1.1
    omega

end MISR.Walk.Marked.Charts
