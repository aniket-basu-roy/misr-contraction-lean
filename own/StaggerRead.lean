module
public import StaggerTable
public import StaggerOmit
public import StaggerSides

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

theorem zero_at {C : Type} {F : Classifier C} {w : Word C} {e : C × C}
    (z : hits F w = 0) (he : e ∈ w) : F e = false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have x := List.mem_filter.mpr (show e ∈ w ∧ F e = true from ⟨he,p⟩)
  rw [← Phase.filter_hits,List.length_eq_zero_iff] at z
  rw [z] at x
  contradiction

omit [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X] in
theorem flag_path (e : Copy P X × Copy P X) (flag : R.flag e = true)
    (r : Bool) (j : Nat) (hj : j < m) :
    (L j).pathOnly (if r then e.1 else e.2).1 := by
  obtain ⟨a,t,b,p,x,y⟩ := (R.flag_iff _ _).mp flag
  rw [← x,← y]
  cases r
  · exact (B.pending a.1).path t (R.resolved_cell p).1 (!b) j hj
  · exact (B.pending a.1).path t (R.resolved_cell p).1 b j hj

variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h

theorem loop_normal (k : Fin m) {w : Word (Copy P X)} (ne : w ≠ []) :
    (out k.val).loopOffer w ↔ (L k.val).loopOffer w ∨
      ∃ a : Label J m N, (B.pending a.1).InternalAt a.2 k ∧ R.omitIndex a ≠ k ∧
      R.table U k a w ∧
      ∀ e ∈ w, (R.primitive k a).touches e.1 ∧ (R.primitive k a).touches e.2 := by
  rw [R.loop_iff _ out h k ne]
  constructor
  · rintro (old|⟨a,hk,ne',p,t⟩)
    · exact .inl old
    · exact .inr ⟨a,hk,ne',p.elim id (fun q => back_back w ▸ R.table_reverse U q),t⟩
  · rintro (old|⟨a,hk,ne',p,t⟩)
    · exact .inl old
    · exact .inr ⟨a,hk,ne',.inl p,t⟩

theorem no_omitted (k : Fin m) (w : Word (Copy P X)) (loop : (out k.val).loopOffer w)
    (e : Copy P X × Copy P X) (he : e ∈ w) (hit : R.flag e = true) :
    ∃ a : Label J m N, ∃ t r, Both (B:=B) a t ∧ (B.pending a.1).pair.tip r t = e.1 ∧
      (B.pending a.1).pair.tip (!r) t = e.2 ∧ R.omitIndex a ≠ k := by
  rcases (R.loop_normal U out h k (List.ne_nil_of_mem he)).mp loop with old|⟨a,_,ne,p,_⟩
  · exact False.elim (Bool.false_ne_true ((zero_at (R.loop_old_hits k old) he).symm.trans hit))
  · obtain ⟨t,r,b,x,y⟩ := R.table_flagged U p he hit
    exact ⟨a,t,r,b,x,y,ne⟩

theorem read_word (k : Fin m) {w : Word (Copy P X)} (off : (out k.val).offer w) :
    w = [] ∨ (L k.val).loopOffer w ∨
      Switches flip w ∧ ∀ e ∈ w, R.flag e = false → Ground L k e := by
  rcases off with nil|path|loop
  · exact .inl nil
  · obtain ⟨sw,edges⟩ := (out k.val).path_read path
    refine .inr (.inr ⟨sw,?_⟩)
    intro e he f
    obtain ⟨p,x,y⟩ := edges e he
    refine ⟨?_,R.path_old _ out h k x,R.path_old _ out h k y⟩
    rw [R.packed_edges _ out h,R.primitive_edges] at p
    rcases p with b|⟨j,t,d,dt,g⟩
    · exact b
    have add : R.Adds (port j false t) (port j true t) :=
      ⟨j.parent,t,false,R.double_resolved k d dt,rfl,rfl⟩
    have add' : R.Adds e.1 e.2 := by
      rcases g with ⟨x1,y1⟩|⟨x1,y1⟩
      · rw [x1,y1]; exact add
      · rw [x1,y1]; exact R.adds_symm add
    exact False.elim (Bool.false_ne_true (f.symm.trans ((R.flag_iff _ _).mpr add')))
  · by_cases nil : w = []
    · exact .inl nil
    rcases (R.loop_normal U out h k nil).mp loop with old|⟨a,_,_,p,_⟩
    · exact .inr (.inl old)
    refine .inr (.inr ⟨p.1,?_⟩)
    intro e he f
    exact (p.2.1 e he).resolve_right fun r => Bool.false_ne_true (f.symm.trans (R.return_flag r))

theorem unchanged (j : Nat) (hj : j < m) (w : Word (Copy P X))
    (off : oldOffers out j w) (z : hits R.flag w = 0) : oldOffers L j w := by
  rcases R.read_word U out h ⟨j,hj⟩ off with nil|loop|⟨sw,edges⟩
  · exact .inl nil
  · exact .inr (.inr loop)
  · exact (L j).read_offer sw fun e he =>
      let b := edges e he (zero_at z he)
      ⟨b.1,b.2.1⟩

theorem split_word (j : Nat) (hj : j < m) (x : Word (Copy P X)) (e : Copy P X × Copy P X)
    (y : Word (Copy P X)) (off : oldOffers out j (x ++ e :: y))
    (hx : hits R.flag x = 0) (hit : R.flag e = true) (hy : hits R.flag y = 0) :
    oldOffers L j (back x) ∧ Follows (matchOf mate) e.1 (back x) ∧
      oldOffers L j y ∧ Follows (matchOf mate) e.2 y := by
  let k : Fin m := ⟨j,hj⟩
  rcases R.read_word U out h k off with nil|loop|⟨sw,edges⟩
  · simp at nil
  · have bad := zero_at (R.loop_old_hits k loop) (show e ∈ x ++ e :: y by simp)
    exact False.elim (Bool.false_ne_true (bad.symm.trans hit))
  · have l : ∀ f ∈ x, Ground L k f :=
      fun f hf => edges f (List.mem_append_left _ hf) (zero_at hx hf)
    have r : ∀ f ∈ y, Ground L k f :=
      fun f hf => edges f (List.mem_append_right _ (List.mem_cons_of_mem _ hf)) (zero_at hy hf)
    have sides := split_follows (mate:=mate) sw (fun f hf => (l f hf).1.reverse.used)
      (fun f hf => (r f hf).1.used)
    have tail : Switches flip y := by
      apply switches_drop [e] y
      exact switches_drop x _ sw
    exact ⟨(L j).reverse ((L j).read_offer (switches_take x _ sw) (fun f hf =>
      ⟨(l f hf).1,(l f hf).2.1⟩)),sides.1,
      (L j).read_offer tail (fun f hf => ⟨(r f hf).1,(r f hf).2.1⟩),sides.2⟩

end MISR.Walk.Overlay.Plan.Round

