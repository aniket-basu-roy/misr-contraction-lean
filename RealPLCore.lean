module
public import RealPLCoreSides
@[expose] public section

/-! A common block shift on the actual starts. The two possible fringe
intervals and the core control *all* uncut returns, without an actuality
test, including returns at a half-open endpoint. -/
namespace MISR.Integration.RealPL
open Lax610153.Returns Lax610153Proofs
open scoped Classical

structure CoreFringe (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (s : ℕ) (r : Fin s)
    (I : Set ℝ) (F : Finset (Set ℝ)) : Prop where
  size : F.card ≤ 2
  part : ∀ B ∈ F, ∃ x ∈ I, x ∉ core h n s r I ∧ B = I ∩ block h n s r x
  convex : ∀ B ∈ F, B.OrdConnected
  apart : ∀ B ∈ F, ∀ D ∈ F, B ≠ D → Disjoint B D
  cover : ∀ x, x ∈ I ∧ x ∉ core h n s r I ↔ ∃ B ∈ F, x ∈ B
  edge : ∀ x ∈ I, h x ∈ I → h x ∈ block h n s r x →
    (x ∈ core h n s r I ∧ h x ∈ core h n s r I) ∨ ∃ B ∈ F, x ∈ B ∧ h x ∈ B

variable {h : ℝ ≃o ℝ} {n : ℝ → ℤ} {s : ℕ} {r : Fin s} {I : Set ℝ} {F : Finset (Set ℝ)}

private theorem one_side (num : Numbering h n) (r : Fin s) (cv : I.OrdConnected)
    (b : Bool) : ∃ D : Finset (Set ℝ), D.card ≤ 1 ∧
      ∀ B, B ∈ D ↔ ∃ x, escapes h n s r I b x ∧ B = I ∩ block h n s r x := by
  by_cases used : ∃ x, escapes h n s r I b x
  · obtain ⟨x,hx⟩ := used
    refine ⟨{I ∩ block h n s r x},by simp,fun B => ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · exact fun eq => ⟨x,hx,eq⟩
    · rintro ⟨y,hy,rfl⟩
      rw [escapes_eq num cv hy hx]
  · refine ⟨∅,by simp,fun B => ⟨fun mem => (Finset.notMem_empty _ mem).elim,?_⟩⟩
    rintro ⟨x,hx,_⟩
    exact (used ⟨x,hx⟩).elim

theorem core_fringe (num : Numbering h n) (r : Fin s) (cv : I.OrdConnected) :
    ∃ F, CoreFringe h n s r I F := by
  obtain ⟨L,l,left⟩ := one_side num r cv false
  obtain ⟨R,u,right⟩ := one_side num r cv true
  let F := L ∪ R
  have size : F.card ≤ 2 := (Finset.card_union_le L R).trans (Nat.add_le_add l u)
  have part (B) (hb : B ∈ F) : ∃ x ∈ I, x ∉ core h n s r I ∧ B = I ∩ block h n s r x := by
    have wit : ∃ b x, escapes h n s r I b x ∧ B = I ∩ block h n s r x := by
      rcases Finset.mem_union.mp hb with bl|br
      · exact ⟨false,(left B).mp bl⟩
      · exact ⟨true,(right B).mp br⟩
    obtain ⟨b,x,hx,eq⟩ := wit
    exact ⟨x,hx.1,(escapes_iff.mp ⟨b,hx⟩).2,eq⟩
  have index (x) (hx : x ∈ I) (no : x ∉ core h n s r I) : I ∩ block h n s r x ∈ F := by
    obtain ⟨b,hb⟩ := escapes_iff.mpr ⟨hx,no⟩
    apply Finset.mem_union.mpr
    cases b
    · exact Or.inl ((left _).mpr ⟨x,hb,rfl⟩)
    · exact Or.inr ((right _).mpr ⟨x,hb,rfl⟩)
  refine ⟨F,size,part,?_,?_,?_,?_⟩
  · intro B hb
    obtain ⟨x,_,_,rfl⟩ := part B hb
    exact cv.inter (block_interval num (Nat.zero_le r.val |>.trans_lt r.isLt) r x)
  · intro B hb D hd ne
    obtain ⟨x,_,_,rfl⟩ := part B hb
    obtain ⟨y,_,_,rfl⟩ := part D hd
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨_,hx⟩ ⟨_,hy⟩
    apply ne
    rw [(block_partition_at r x).2 z hx,(block_partition_at r y).2 z hy]
  · intro x
    constructor
    · rintro ⟨hx,no⟩
      exact ⟨_,index x hx no,hx,(block_partition_at r x).1⟩
    · rintro ⟨B,hb,xb⟩
      obtain ⟨t,_,no,rfl⟩ := part B hb
      refine ⟨xb.1,fun inside => no ?_⟩
      change block h n s r t ⊆ I
      rw [(block_partition_at r t).2 x xb.2]
      exact inside
  · intro x hx hy same
    by_cases yes : x ∈ core h n s r I
    · exact Or.inl ⟨yes,core_closed yes same⟩
    · exact Or.inr ⟨_,index x hx yes,⟨hx,(block_partition_at r x).1⟩,hy,same⟩

theorem CoreFringe.at_point (f : CoreFringe h n s r I F) {B : Set ℝ} (hb : B ∈ F)
    {x : ℝ} (hx : x ∈ B) : B = I ∩ block h n s r x := by
  obtain ⟨t,_,_,rfl⟩ := f.part B hb
  rw [(block_partition_at r t).2 x hx.2]

theorem CoreFringe.unique (f : CoreFringe h n s r I F) (x : ℝ)
    (hx : x ∈ I) (no : x ∉ core h n s r I) : ∃! B, B ∈ F ∧ x ∈ B := by
  obtain ⟨B,hb,xb⟩ := (f.cover x).mp ⟨hx,no⟩
  exact ⟨B,⟨hb,xb⟩,fun _ hd => (f.at_point hd.1 hd.2).trans (f.at_point hb xb).symm⟩

theorem CoreFringe.moving (f : CoreFringe h n s r I F) {B : Set ℝ} (hb : B ∈ F)
    {x : ℝ} (hx : x ∈ B) : h x ≠ x := by
  obtain ⟨hx',no⟩ := (f.cover x).mpr ⟨B,hb,hx⟩
  exact fun fixed => no (core_fixed hx' fixed)

theorem trim_core {ι : Type} (num : Numbering h n) (hs : 0 < s) (cv : I.OrdConnected)
    (V : Finset ι) (time : ι → ℝ) : ∃ r : Fin s, ∃ F, CoreFringe h n s r I F ∧
      s * (V.filter (fun i => h (time i) ∉ block h n s r (time i))).card ≤ V.card := by
  obtain ⟨r,small⟩ := trim_actual num hs V time
  obtain ⟨F,f⟩ := core_fringe num r cv
  exact ⟨r,F,f,small⟩

end MISR.Integration.RealPL
