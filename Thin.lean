module
/-
SPDX-License-Identifier: Apache-2.0

Endpoint selection is adapted from Sándor Kisfaludi-Bak's
RectangleIndependentSet, proof module ExtendEndpoints.lean, Lax 610153
(commit 5efe45791efa80dfa1f3fb14acf38370afbe6f3f), formalized by
GPT-6.3 Astra and GPT-6.2 Sol. The upstream selection lemmas are
file-private. Here the open neighborhoods additionally preserve strict
gaps between original longitudinal intervals.
-/
public import SharedScales
@[expose] public section

/-!
A lossless dissection for arbitrary mixtures of horizontal and vertical
segments with bounded vertical stabbing of horizontal segments. No
bound on the number of vertical segments is needed.
-/

namespace MISR.Integration.Thin
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Extensions
open Lax610153.Regions Lax610153.Lines Lax610153.SegmentDissection
open Lax610153.GroupSweep Lax610153.SegmentTrees Lax610153.SweepCharges
open Lax610153Proofs
open scoped Classical

/-- Closed horizontal intervals stabbed by x. -/
noncomputable def stabbed {ι : Type} (S : ι → Segment) (V : Finset ι) (x : ℝ) :=
  V.filter (fun i => (S i).vertical = false ∧ x ∈ Set.Icc (S i).lo (S i).hi)

def Depth {ι : Type} (S : ι → Segment) (V : Finset ι) (D : ℕ) : Prop :=
  ∀ x, (stabbed S V x).card ≤ D

-- File-private helpers from ExtendEndpoints.lean.
def ends (t : Segment) : Set ℝ := {t.lo, t.hi}

theorem extend_inside {s : Segment} {H : Box ℝ}
    (room : points s ⊆ interior (boxSet H)) {D : Set ℝ} (fin : D.Finite) :
    ∃ t : Segment, onLine s t ∧ points s ⊆ points t ∧ points t ⊆ boxSet H ∧
      Disjoint (ends t) D := by
  let I := if s.vertical then H.y else H.x
  have a := room ((along_mem (s := s)).mpr (show s.lo ∈ Set.Icc s.lo s.hi from ⟨le_rfl,s.length_pos.le⟩))
  have b := room ((along_mem (s := s)).mpr (show s.hi ∈ Set.Icc s.lo s.hi from ⟨s.length_pos.le,le_rfl⟩))
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc] at a b
  have left : I.lo < s.lo := by
    cases h : s.vertical
    · simpa [I,along,h] using a.1.1
    · simpa [I,along,h] using a.2.1
  have right : s.hi < I.hi := by
    cases h : s.vertical
    · simpa [I,along,h] using b.1.2
    · simpa [I,along,h] using b.2.2
  obtain ⟨l,hl,nl⟩ := (Set.Ioo_infinite left).exists_notMem_finite fin
  obtain ⟨r,hr,nr⟩ := (Set.Ioo_infinite right).exists_notMem_finite fin
  let t : Segment := ⟨s.vertical,l,r,s.level,hl.2.trans (s.length_pos.trans hr.1)⟩
  refine ⟨t,⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := on_rod hp
    exact (along_mem (s := t)).mpr ⟨hl.2.le.trans hx.1,hx.2.trans hr.1.le⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := on_rod hp
    have h : x ∈ Set.Icc I.lo I.hi := ⟨hl.1.le.trans hx.1,hx.2.trans hr.2.le⟩
    cases hv : s.vertical
    · refine ⟨by simpa [I,along,t,hv] using h, ?_⟩
      simpa [along,t,hv] using Set.Ioo_subset_Icc_self a.2
    · refine ⟨?_,by simpa [I,along,t,hv] using h⟩
      simpa [along,t,hv] using Set.Ioo_subset_Icc_self a.1
  · exact Set.disjoint_left.mpr fun x hx => by
      rcases (show x = l ∨ x = r from hx) with rfl | rfl
      · exact nl
      · exact nr

variable {ι : Type} {S : ι → Segment} {V : Finset ι} {B : Box ℝ}

theorem choose_extensions (H : ι → Box ℝ) (A : Finset ι)
    (room : ∀ i ∈ A, points (S i) ⊆ interior (boxSet (H i)))
    {D : Set ℝ} (fin : D.Finite) :
    ∃ T : ι → Segment, (∀ i ∈ A, onLine (S i) (T i) ∧ points (S i) ⊆ points (T i) ∧
        points (T i) ⊆ boxSet (H i) ∧ Disjoint (ends (T i)) D) ∧
      (A : Set ι).PairwiseDisjoint (fun i => ends (T i)) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨S,by simp,by simp⟩
  | @insert i A fresh ih =>
    obtain ⟨T,ok,apart⟩ := ih fun j hj => room j (Finset.mem_insert_of_mem hj)
    have finite : (D ∪ ⋃ j ∈ A, ends (T j)).Finite :=
      fin.union (A.finite_toSet.biUnion fun j _ => (Set.finite_singleton (T j).hi).insert (T j).lo)
    obtain ⟨t,same,sub,inside,safe⟩ := extend_inside (room i (Finset.mem_insert_self ..)) finite
    let U := Function.update T i t
    have eq (j : ι) (hj : j ∈ A) : U j = T j :=
      Function.update_of_ne (show j ≠ i from fun h => fresh (h ▸ hj)) _ _
    refine ⟨U,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [show U j = t from Function.update_self ..]
        exact ⟨same,sub,inside,safe.mono_right Set.subset_union_left⟩
      · rw [eq j hj]
        exact ok j hj
    · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert_of_notMem (show i ∉ (A : Set ι) from fresh)]
      constructor
      · intro j hj k hk ne
        change Disjoint (ends (U j)) (ends (U k))
        rw [eq j hj,eq k hk]
        exact apart hj hk ne
      · intro j hj
        rw [show U i = t from Function.update_self ..,eq j hj]
        exact safe.mono_right ((Set.subset_iUnion₂ (s := fun k _ => ends (T k)) j hj).trans
          Set.subset_union_right)

theorem distinct_projection {s t : Segment}
    (support : ¬onLine s t) (apart : Disjoint (ends s) (ends t))
    (left : t.level ∉ ends s) (right : s.level ∉ ends t) :
    Disjoint (heights s) (heights t) ∧ Disjoint (heights (turn s)) (heights (turn t)) := by
  cases a : s.vertical <;> cases b : t.vertical <;>
    simp only [onLine,a,b,heights,turn,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,true_and] at *
  · exact ⟨Set.disjoint_singleton.mpr (Ne.symm support),apart⟩
  · exact ⟨Set.disjoint_singleton_left.mpr right,Set.disjoint_singleton_right.mpr left⟩
  · exact ⟨Set.disjoint_singleton_right.mpr left,Set.disjoint_singleton_left.mpr right⟩
  · exact ⟨apart,Set.disjoint_singleton.mpr (Ne.symm support)⟩

variable {D : ℕ}

def corridor (S : ι → Segment) (V : Finset ι) (s : Segment) : Region :=
  (⋂ i ∈ V.filter (fun i => (S i).hi < s.lo),
     {p | ((S i).hi + s.lo)/2 < axis s p}) ∩
  (⋂ i ∈ V.filter (fun i => s.hi < (S i).lo),
     {p | axis s p < (s.hi + (S i).lo)/2})

theorem open_corridor (s : Segment) : IsOpen (corridor S V s) := by
  have cont : Continuous (axis s) := by
    cases h : s.vertical
    · rw [show axis s = fun p : Point => p.1 from funext fun p => by simp [axis,h]]
      exact continuous_fst
    · rw [show axis s = fun p : Point => p.2 from funext fun p => by simp [axis,h]]
      exact continuous_snd
  exact (isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const cont).inter
    (isOpen_biInter_finset fun _ _ => isOpen_lt cont continuous_const)

theorem along_axis (s t : Segment) (h : t.vertical = s.vertical) (x : ℝ) :
    axis s (along t x) = x := by
  cases v : s.vertical <;> simp [axis,along,h,v]

theorem in_corridor (s : Segment) : points s ⊆ corridor S V s := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := on_rod hp
  constructor
  · apply Set.mem_iInter₂.mpr
    intro i hi
    change ((S i).hi + s.lo)/2 < axis s (along s x)
    rw [along_axis _ _ rfl]
    linarith [hx.1,(Finset.mem_filter.mp hi).2]
  · apply Set.mem_iInter₂.mpr
    intro i hi
    change axis s (along s x) < (s.hi + (S i).lo)/2
    rw [along_axis _ _ rfl]
    linarith [hx.2,(Finset.mem_filter.mp hi).2]

/-- A maximum original left endpoint witnesses the entire extended
clique of intervals. This covers intervals meeting only at an endpoint. -/
theorem depth_transfer {T : ι → Segment} (depth : Depth S V D)
    (same : ∀ i ∈ V, (T i).vertical = (S i).vertical)
    (gaps : ∀ i ∈ V, ∀ j ∈ V, (S i).hi < (S j).lo → (T i).hi < (T j).lo) :
    Depth T V D := by
  intro x
  by_cases ne : (stabbed T V x).Nonempty
  · obtain ⟨i,hi,maximal⟩ := Finset.exists_max_image (stabbed T V x) (fun i => (S i).lo) ne
    obtain ⟨iv,_,ile,_⟩ := Finset.mem_filter.mp hi
    refine le_trans (Finset.card_le_card ?_) (depth (S i).lo)
    intro j hj
    obtain ⟨jv,horizontal,_,jge⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨jv,(same j jv).symm.trans horizontal,maximal j hj,?_⟩
    exact le_of_not_gt fun lt => (gaps j jv i iv lt).not_ge (ile.trans jge)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.card_empty]
    exact Nat.zero_le _

/-- Endpoint perturbation in disjoint boxes, restricted by the midpoint
between each strictly separated pair of longitudinal intervals. -/
theorem extend_with_depth (h : Input S V B) (depth : Depth S V D) :
    ∃ T : ι → Segment, Free T V B ∧ Depth T V D ∧
      ∀ i ∈ V, points (S i) ⊆ points (T i) := by
  let O := fun i => openBox B ∩ corridor S V (S i)
  obtain ⟨H,room,disj⟩ := segment_boxes_of_disjoint h.separate O
    (fun i _ => (isOpen_Ioo.prod isOpen_Ioo).inter (open_corridor (S i)))
    (fun i hi => Set.subset_inter (h.inside i hi) (in_corridor (S i)))
  obtain ⟨T,ok,apart⟩ := choose_extensions H V (fun i hi => (room i hi).2.1)
    (V.finite_toSet.image fun i => (S i).level)
  have away (i j : ι) (hi : i ∈ V) (hj : j ∈ V) : (T j).level ∉ ends (T i) :=
    fun mem => Set.disjoint_left.mp (ok i hi).2.2.2 mem ⟨j,hj,(ok j hj).1.2.symm⟩
  have distinct (i j : ι) (hi : i ∈ V) (hj : j ∈ V) (ne : i ≠ j) :=
    distinct_projection (s := T i) (t := T j)
      (fun same => h.supports hi hj ne
        ⟨(ok j hj).1.1.symm.trans (same.1.trans (ok i hi).1.1),
         (ok j hj).1.2.symm.trans (same.2.trans (ok i hi).1.2)⟩)
      (apart hi hj ne) (away i j hi hj) (away j i hj hi)
  have within (i : ι) (hi : i ∈ V) : points (T i) ⊆ O i :=
    (ok i hi).2.2.1.trans (room i hi).2.2
  refine ⟨T,⟨fun i hi => (within i hi).trans Set.inter_subset_left,
    fun i hi j hj ne => (disj hi hj ne).mono (ok i hi).2.2.1 (ok j hj).2.2.1,
    fun i hi j hj ne => (distinct i j hi hj ne).1,
    fun i hi j hj ne => (distinct i j hi hj ne).2⟩,
    depth_transfer depth (fun i hi => (ok i hi).1.1) ?_,fun i hi => (ok i hi).2.1⟩
  intro i hi j hj gap
  have lhs := (within i hi (along_mem (s := T i) (x := (T i).hi) |>.mpr
    ⟨(T i).length_pos.le,le_rfl⟩)).2.2
  have rhs := (within j hj (along_mem (s := T j) (x := (T j).lo) |>.mpr
    ⟨le_rfl,(T j).length_pos.le⟩)).2.1
  have right : axis (S i) (along (T i) (T i).hi) < ((S i).hi + (S j).lo)/2 :=
    Set.mem_iInter₂.mp lhs j (Finset.mem_filter.mpr ⟨hj,gap⟩)
  have left : ((S i).hi + (S j).lo)/2 < axis (S j) (along (T j) (T j).lo) :=
    Set.mem_iInter₂.mp rhs i (Finset.mem_filter.mpr ⟨hi,gap⟩)
  rw [along_axis (S i) (T i) (ok i hi).1.1] at right
  rw [along_axis (S j) (T j) (ok j hj).1.1] at left
  exact right.trans left

def leftBox (B : Box ℝ) (t : ℝ) : Box ℝ := ⟨⟨B.x.lo,t⟩,B.y⟩

theorem box_is_region (h : proper B) : IsRegion (boxSet B) := by
  exact ⟨1,fun _ => B,fun _ => h, by rw [Set.iUnion_const]⟩

theorem safe_prefix {s : Segment} {t : ℝ}
    (inside : points s ⊆ openBox B) (off : t ≠ s.level)
    (miss : ¬(s.vertical = false ∧ t ∈ Set.Icc s.lo s.hi)) :
    respects s (boxSet (leftBox B t)) := by
  have side : (∀ p ∈ points s, p.1 < t) ∨ (∀ p ∈ points s, t < p.1) := by
    cases h : s.vertical
    · rcases lt_or_ge t s.lo with le | ge
      · right
        intro p hp
        obtain ⟨x,hx,rfl⟩ := on_rod hp
        simpa [along,h] using le.trans_le hx.1
      · have gt : s.hi < t := lt_of_not_ge fun le => miss ⟨h,ge,le⟩
        left
        intro p hp
        obtain ⟨x,hx,rfl⟩ := on_rod hp
        simpa [along,h] using hx.2.trans_lt gt
    · rcases lt_or_gt_of_ne off with lt | gt
      · right
        intro p hp
        obtain ⟨x,_,rfl⟩ := on_rod hp
        simpa [along,h] using lt
      · left
        intro p hp
        obtain ⟨x,_,rfl⟩ := on_rod hp
        simpa [along,h] using gt
  rcases side with early | late
  · left
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact fun p hp => ⟨⟨(inside hp).1.1,early p hp⟩,(inside hp).2⟩
  · exact Or.inr (Set.disjoint_left.mpr fun p hp h => (late p hp).not_ge h.1.2)

/-- Generic vertical lines give a nested sweep. The event support ignores
a finite set, so no vertical input segment is charged to a prefix. -/
theorem frame_sweep {K d : ℕ} (h : proper B)
    (inside : ∀ i ∈ V, points (S i) ⊆ openBox B) (depth : Depth S V D)
    (sidesK : 8 ≤ K) (capacity : D ≤ K*d) : Swept S V K d (boxSet B) := by
  let Z : Set ℝ := (fun i => (S i).level) '' (V : Set ι)
  let U : Set Region := {R | ∃ t ∈ Set.Ioo B.x.lo B.x.hi,
    t ∉ Z ∧ R = boxSet (leftBox B t)}
  have nested (t u : ℝ) (le : t ≤ u) :
      boxSet (leftBox B t) ⊆ boxSet (leftBox B u) := by
    intro p hp
    exact ⟨⟨hp.1.1,hp.1.2.trans le⟩,hp.2⟩
  refine ⟨box_is_region h,(box_sides_le_eight B).trans sidesK,
    U,?_,?_,⟨Z,(V.finite_toSet.image _).countable,?_⟩,?_⟩
  · rintro _ ⟨t,ht,_,rfl⟩
    exact ⟨box_is_region ⟨ht.1,h.2⟩,fun p hp => ⟨⟨hp.1.1,hp.1.2.trans ht.2.le⟩,hp.2⟩,
      (box_sides_le_eight _).trans sidesK⟩
  · rintro _ ⟨t,_,_,rfl⟩ _ ⟨u,_,_,rfl⟩
    exact (le_total t u).imp (nested t u) (nested u t)
  · intro p hp px _
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc] at hp
    refine ⟨_,⟨p.1,hp.1,px,rfl⟩,subset_closure ?_,?_⟩
    · exact ⟨⟨hp.1.1.le,le_rfl⟩,Set.Ioo_subset_Icc_self hp.2⟩
    · rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
      exact fun hin => (lt_irrefl p.1) hin.1.2
  · rintro _ ⟨t,_,off,rfl⟩
    refine ⟨stabbed S V t,(depth t).trans capacity,?_⟩
    intro i hi keep
    exact safe_prefix (inside i hi) (fun e => off ⟨i,hi,e.symm⟩)
      (fun e => keep (Finset.mem_filter.mpr ⟨hi,e⟩))

/-- A concrete zero-transition certificate for the general gluing theorem. -/
theorem scale_input {k c K L : ℕ} (h : proper B) (input : Input S V B)
    (depth : Depth S V D) (hc : 1 ≤ c) (hK : 8 ≤ K) (capacity : D ≤ K*L) :
    ScaleInput B S V k c K L := by
  have p : Packed B S V K L {boxSet B} := by
    refine ⟨?_,?_,by simp,?_,?_⟩
    · intro P hp
      obtain rfl := Finset.mem_singleton.mp hp
      exact frame_sweep h input.inside depth hK capacity
    · intro P hp
      obtain rfl := Finset.mem_singleton.mp hp
      refine ⟨box_open_nonempty h,?_⟩
      rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
      exact isPreconnected_Ioo.prod isPreconnected_Ioo
    · intro P hp Q hq different
      exact (different ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim
    · intro i hi
      refine ⟨boxSet B,Finset.mem_singleton_self _,?_⟩
      rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
      exact input.inside i hi
  refine ⟨V,Finset.Subset.refl _,?_,L,1,0,le_rfl,hc,Nat.zero_le _,p,.done⟩
  exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

theorem terminal_estimate (p D : ℕ) (small : p ≤ 8) :
    192*(p + 2*(2*(p+8)^2 + 8*(8*D + 8*(8+1)^2))^2 + 1)^2 ≤ 2^60*(D+1)^4 := by
  have first : 2*(p+8)^2 + 8*(8*D + 8*(8+1)^2) ≤ 5696*(D+1) := by
    have sq : (p+8)^2 ≤ 256 := Nat.pow_le_pow_left (show p+8 ≤ 16 by omega) 2
    omega
  have second : p + 2*(2*(p+8)^2 + 8*(8*D + 8*(8+1)^2))^2 + 1 ≤
      65000000*(D+1)^2 := by
    have sq := Nat.pow_le_pow_left first 2
    rw [mul_pow] at sq
    have one : 1 ≤ (D+1)^2 := Nat.pow_pos (Nat.succ_pos D)
    omega
  refine (Nat.mul_le_mul_left 192 (Nat.pow_le_pow_left second 2)).trans ?_
  rw [mul_pow,← pow_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right ((D+1)^4) (by decide : 192*65000000^2 ≤ 2^60)

/-- Lossless isolation of every input segment. There is no restriction
on the number or arrangement of vertical segments apart from Input.
The bound also applies when the original endpoints have coordinate ties. -/
theorem isolate_all (h : proper B) (input : Input S V B) (depth : Depth S V D) :
    isolates S V (boxSet B) (2^60*(D+1)^4) := by
  obtain ⟨T,free,thin,extendsAll⟩ := extend_with_depth input depth
  have sw := frame_sweep (K := 8) (d := D) h free.inside thin le_rfl (by omega)
  have inside : ∀ i ∈ V, points (T i) ⊆ interior (boxSet B) := by
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact free.inside
  have t := group_terminal sw (Set.Subset.refl _) (box_is_region h) free inside
  obtain ⟨A,f,tree,inj,loc⟩ := widen_isolation t
    (terminal_estimate _ _ (box_sides_le_eight B))
  exact ⟨A,f,tree,inj,fun i hi => ⟨(loc i hi).1,(extendsAll i hi).trans (loc i hi).2⟩⟩

/-- Explicit single-exponential specialization of the lossless result. -/
theorem isolate_linear {k A : ℕ} (hk : 1 ≤ k) (h : proper B) (input : Input S V B)
    (depth : Depth S V D) (small : D+1 ≤ 2^(A*k)) :
    isolates S V (boxSet B) (2^((60+4*A)*k)) := by
  apply widen_isolation (isolate_all h input depth)
  refine (Nat.mul_le_mul_left (2^60) (Nat.pow_le_pow_left small 4)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,Nat.mul_assoc 4 A k]
  omega

end MISR.Integration.Thin
