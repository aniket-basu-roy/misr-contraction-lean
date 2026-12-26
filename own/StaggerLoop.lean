module
public import StaggerFlag

/-! # Locating a nonempty cyclic offer after installation

A cyclic word lives either on a surviving old cyclic list or on the
single primitive list of a non-omitting internal version. Nonemptiness
lets either direction recover a live parameter from a touched vertex,
so the statement is independent of empty padding and its word tables.
-/
@[expose] public section
namespace MISR.Walk.Overlay

/-- The physical vertex of a copy occurs on a row of this strip.
This is definitionally the same as Layer.touches on a layer's strip. -/
def Strip.touches {U P Y : Type} [LE U] [LE Y] (s : Strip U P Y) (z : Copy P Y) :=
  ∃ i t, i ≤ s.d ∧ s.dom t ∧ (s.entry t i).1 = z.1

namespace Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]

/-- This needs no correctness assumption on the old word tables.
A newly installed edge has its source on an old path in every version. -/
theorem loop_old_hits (k : Fin m) {w : Word (Copy P X)} (g : (L k.val).loopOffer w) :
    hits R.flag w = 0 := by
  obtain ⟨i,cyc,_,touch⟩ := g
  by_cases zero : hits R.flag w = 0
  · exact zero
  obtain ⟨l,⟨z,v⟩,r,eq,_,flag,_⟩ := first_hit (show 0 < hits R.flag w by omega)
  obtain ⟨d,t,row⟩ := (touch (z,v) (by rw [eq]; simp)).1
  obtain ⟨a,x,b,act,rfl,_⟩ := (R.flag_iff z v).mp flag
  have path := (B.pending a.1).path x (R.resolved_cell act).1 b k.val k.isLt i d t row
  rw [path] at cyc
  contradiction

variable (W : Permissions J X P m N)

/-- Inspect the actual address and the actual constructor.
In the gap case containment in the old row list suffices. -/
private theorem emit_cycle (k : Fin m) (b : R.Addr k) :
    let T := (R.emit k W b).parts.strip
    let words := (R.emit k W b).words
    T.cyclic = true →
    (∃ i, ((L k.val).rows i).cyclic = true ∧ words = (L k.val).cyclicWords i ∧
      ∀ z, T.touches z → (L k.val).touches i z) ∨
    (∃ a : Label J m N, (B.pending a.1).InternalAt a.2 k ∧ R.omitIndex a ≠ k ∧
      words = W k a ∧ T = R.primitive k a) := by
  cases b with
  | inr gap =>
    intro T words cyc
    refine Or.inl ⟨gap.val.idx,cyc,rfl,?_⟩
    rintro z ⟨d,t,hd,ht,e⟩
    exact ⟨d,t,hd,(R.uncut k gap).inside t ht,e⟩
  | inl job =>
    cases job with
    | inr q =>
      intro T words cyc
      have path : T.cyclic = false := (R.op k W (.inr q)).parts.flag
      rw [path] at cyc
      contradiction
    | inl a =>
      intro T words cyc
      have yes : R.cyclic k (.inl a) = true :=
        (R.op k W (.inl a)).parts.flag.symm.trans cyc
      have single : two (B:=B) k (.inl a) ≠ true := by
        intro bad
        rw [R.double_path k _ bad] at yes
        contradiction
      have hk : (B.pending a.1).InternalAt a.2 k :=
        Classical.byContradiction fun no => single ((double_iff k a).mpr no)
      exact Or.inr ⟨a,hk,(R.primitive_cyclic k hk).mp yes,rfl,
        Parts.build_single (L k.val) _ _ _ _ _ (R.chart k (.inl a))
          (R.region_convex k (.inl a)) (endSlot k (.inl a)) (fun r => R.links k _)
          (R.bridge k (.inl a)) (R.double_path k (.inl a)) single⟩

omit [Std.IsLinearOrder X] in
private theorem touched_live {T : Strip X P X} {w : Word (Copy P X)}
    (ne : w ≠ []) (touch : ∀ e ∈ w, T.touches e.1 ∧ T.touches e.2) :
    ∃ t, T.dom t := by
  cases w with
  | nil => contradiction
  | cons e w =>
    obtain ⟨_,t,_,ht,_⟩ := (touch e (by simp)).1
    exact ⟨t,ht⟩

variable {M : Nat} (out : Nat → Layer X P X M R.next) (h : R.Packed W out)
include h

theorem loop_iff (k : Fin m) {w : Word (Copy P X)} (ne : w ≠ []) :
    (out k.val).loopOffer w ↔ (L k.val).loopOffer w ∨
      ∃ a : Label J m N, (B.pending a.1).InternalAt a.2 k ∧ R.omitIndex a ≠ k ∧
        (W k a w ∨ W k a (back w)) ∧
        ∀ e ∈ w, (R.primitive k a).touches e.1 ∧ (R.primitive k a).touches e.2 := by
  constructor
  · rintro ⟨i,cyc,words,touch⟩
    have live := touched_live (T := (out k.val).rows i) ne touch
    obtain ⟨j,rows,perm⟩ := (h k).2.2.2.2 i live
    let b := (R.addresses k).get j
    change (out k.val).rows i = (R.emit k W b).parts.strip at rows
    change (out k.val).cyclicWords i = (R.emit k W b).words at perm
    change ∀ e ∈ w, ((out k.val).rows i).touches e.1 ∧ ((out k.val).rows i).touches e.2 at touch
    rw [rows] at touch cyc
    rw [perm] at words
    rcases R.emit_cycle W k b cyc with ⟨s,cs,p,sub⟩ | ⟨a,hk,omitK,p,T⟩
    · rw [p] at words
      exact Or.inl ⟨s,cs,words,fun e he => ⟨sub _ (touch e he).1,sub _ (touch e he).2⟩⟩
    · rw [p] at words
      rw [T] at touch
      exact Or.inr ⟨a,hk,omitK,words,touch⟩
  · rintro (⟨s,cyc,words,touch⟩ | ⟨a,hk,omitK,words,touch⟩)
    · have live := touched_live (T := (L k.val).rows s) ne touch
      obtain ⟨i,rows,perm⟩ := R.cycle_unchanged W out h k s cyc live
      refine ⟨i,by rw [rows]; exact cyc,by rw [perm]; exact words,?_⟩
      change ∀ e ∈ w, ((out k.val).rows i).touches e.1 ∧ ((out k.val).rows i).touches e.2
      rw [rows]
      exact touch
    · obtain ⟨t,ht⟩ := touched_live ne touch
      obtain ⟨i,rows,perm⟩ := R.primitive_kept W out h k a hk ⟨t,(R.primitive_dom k hk t).mp ht⟩
      refine ⟨i,by rw [rows]; exact (R.primitive_cyclic k hk).mpr omitK,by rw [perm]; exact words,?_⟩
      change ∀ e ∈ w, ((out k.val).rows i).touches e.1 ∧ ((out k.val).rows i).touches e.2
      rw [rows]
      exact touch

end Plan.Round
end MISR.Walk.Overlay
