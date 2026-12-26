module
public import StaggerPhysical

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h

/-- Prefix closure of the manuscript model is stable. Reversal gives
suffixes as well, hence arbitrary factors. -/
theorem post_prefix (closed : PrefixClosed m (oldOffers L)) :
    PrefixClosed m (oldOffers out) := by
  intro j hj x y off
  let k : Fin m := ⟨j,hj⟩
  by_cases nil : x = []
  · exact .inl nil
  have ne : x ++ y ≠ [] := by simp [nil]
  rcases off with empty|⟨i,p,t,d,r,l,b,eq⟩|loop
  · contradiction
  · exact .inr (.inl ⟨i,p,t,d,r,l,y ++ b,by rw [eq,List.append_assoc x]⟩)
  right
  right
  apply (R.loop_normal U out h k nil).mpr
  rcases (R.loop_normal U out h k ne).mp loop with old|⟨a,hk,keep,p,touch⟩
  · left
    rcases closed j hj x y (.inr (.inr old)) with z|path|cycle
    · contradiction
    · obtain ⟨s,cyc,_,touch⟩ := old
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ nil
      have atPath := (((L j).path_read path).2 _ he).2.1
      obtain ⟨d,t,row⟩ := (touch _ (List.mem_append_left y he)).1
      exact False.elim (Bool.false_ne_true ((atPath _ _ _ row).symm.trans cyc))
    · exact cycle
  · exact .inr ⟨a,hk,keep,R.table_factor U k a [] x y p,
      fun e he => touch e (List.mem_append_left y he)⟩

theorem post_factors (closed : PrefixClosed m (oldOffers L))
    (j : Nat) (hj : j < m) (x y z : Word (Copy P X))
    (off : oldOffers out j (x ++ (y ++ z))) : oldOffers out j y := by
  have pref := R.post_prefix U out h closed j hj
  have rev := (out j).reverse off
  have eq : back (x ++ (y ++ z)) = back (y ++ z) ++ back x := by simp [back]
  rw [eq] at rev
  have s := (out j).reverse (pref _ _ rev)
  rw [back_back] at s
  exact pref y z s

/-- Identify the actual maximizers and common old factor, and recover
the physical labels for every witnessing version of the installed word. -/
theorem installed_evidence {w : Word (Copy P X)} (k : Fin m) (off : oldOffers out k.val w)
    (multi : 2 ≤ hits R.flag w) :
    ∃ (a : Label J m N) (H : PhaseEvidence m (oldOffers L) (oldOffers out)
        (matchOf mate) R.flag w),
      H.P = winners B a ∧ (∀ i : Fin m, oldOffers out i.val w ↔ R.phase (U a) i.val w) ∧
      ∃ x e y f, hits R.flag x = 0 ∧ R.flag e = true ∧ R.flag f = true ∧
        w = x ++ e :: (H.u ++ f :: y) := by
  obtain ⟨a,_,all⟩ := R.common_phase U out h k off multi
  have ok := (all k).mp off
  cases u : U a with
  | plain _ => rw [u] at ok; exact False.elim ok
  | moving A c ts res eq =>
    rw [u,phase] at ok
    let S := R.system a A c ts res eq
    obtain ⟨Q,_,sub⟩ := ok
    obtain ⟨E,i,lim,hp,_,_,_,_,x,y,hx,word⟩ := Q.derive S.covers_self sub multi
    have incl : ∀ j, j < m → oldOffers out j w → S.offers j w := by
      intro j hj p
      have q := (all ⟨j,hj⟩).mp p
      rw [u] at q
      exact q
    let H : PhaseEvidence m (oldOffers L) (oldOffers out) (matchOf mate) R.flag w :=
      { E with localPhase := fun l hl p => E.localPhase l hl (incl _ (E.P.valid l hl) p) }
    exact ⟨a,H,hp,all,x,Q.jump i,y,Q.jump (i+1),hx,Q.flagged _ (by omega),
      Q.flagged _ (by omega),word⟩

end MISR.Walk.Overlay.Plan.Round

