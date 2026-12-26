module
public import SpliceRows

/-! # Installation of a joining interval by concatenation

Both old paths are restricted to their corresponding images of D. The
two old occurrences may come from disjoint parts of the same list.
The output has exactly one bridge at index s.d and no parameter cuts.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Strip.Chart
variable {X P : Type} [LE X] [Std.IsLinearOrder X]
    {s q : Strip X P X} {D : X → Prop} (a : Chart s D) (b : Chart q D)
    (conv : ConvexI D) (r p : Bool)

def join : Strip X P X where
  dom := D
  convex := conv
  d := s.d+1+q.d
  panel := fun i => if s.joinSide i then q.panel (s.joinRow q r p i)
                     else s.panel (s.joinRow q r p i)
  level := fun i => if s.joinSide i then fun t => q.level (s.joinRow q r p i) (b.toOld t)
                    else fun t => s.level (s.joinRow q r p i) (a.toOld t)
  port := fun i => if s.joinSide i then
      (if p then !q.port (s.joinRow q r p i) else q.port (s.joinRow q r p i))
    else (if r then s.port (s.joinRow q r p i) else !s.port (s.joinRow q r p i))
  oriented := by
    intro i hi
    have le := s.join_le q r p hi
    split at le <;> rename_i h
    · rw [ite_eq_left h]
      exact b.row_order _ le
    · rw [ite_eq_right h]
      exact a.row_order _ le
  inject := by
    intro i hi
    have le := s.join_le q r p hi
    split at le <;> rename_i h
    · rw [ite_eq_left h]
      exact fun t u ht hu eq => b.inj t u ht hu
        (q.inject _ le _ _ (b.inside t ht) (b.inside u hu) eq)
    · rw [ite_eq_right h]
      exact fun t u ht hu eq => a.inj t u ht hu
        (s.inject _ le _ _ (a.inside t ht) (a.inside u hu) eq)
  image := by
    intro i hi
    have le := s.join_le q r p hi
    split at le <;> rename_i h
    · rw [ite_eq_left h]
      exact b.row_image _ le
    · rw [ite_eq_right h]
      exact a.row_image _ le
  cyclic := false

theorem join_vertex (t : X) (i : Nat) :
    ((a.join b conv r p).entry t i).1 = if s.joinSide i then
      (q.entry (b.toOld t) (s.joinRow q r p i)).1
    else (s.entry (a.toOld t) (s.joinRow q r p i)).1 := by
  cases h : s.joinSide i <;> simp only [entry,join,h,ite_true,Bool.false_eq_true,ite_false]

theorem join_left (t : X) {i : Nat} (hi : i ≤ s.d) :
    (a.join b conv r p).entry t i = s.orientedEntry (!r) (a.toOld t) i := by
  have side : s.joinSide i = false := by simp [joinSide,Nat.not_lt.mpr hi]
  cases r <;> simp [entry, join, joinRow, side, orientedEntry, flip]

theorem join_right (t : X) {i : Nat} (hi : s.d < i) :
    (a.join b conv r p).entry t i = q.orientedEntry p (b.toOld t) (i-(s.d+1)) := by
  have side : s.joinSide i = true := by simp [joinSide,hi]
  cases p <;> simp [entry, join, joinRow, side, orientedEntry, flip]

theorem bridge (t : X) :
    flip ((a.join b conv r p).entry t s.d) = s.tip r (a.toOld t) ∧
    (a.join b conv r p).entry t (s.d+1) = q.tip p (b.toOld t) := by
  rw [a.join_left b conv r p t (Nat.le_refl _),orientedEntry_finish,Bool.not_not,
      a.join_right b conv r p t (Nat.lt_succ_self _),Nat.sub_self,orientedEntry_start]
  exact ⟨rfl,rfl⟩

theorem join_linked {M : Copy P X → Option (Copy P X)}
    (hs : s.Linked M) (hq : q.Linked M)
    (cross : ∀ t, D t → M (s.tip r (a.toOld t)) = some (q.tip p (b.toOld t)) ∧
      M (q.tip p (b.toOld t)) = some (s.tip r (a.toOld t))) :
    (a.join b conv r p).Linked M := by
  intro t ht i hi
  change i < s.d+1+q.d at hi
  rcases Nat.lt_trichotomy i s.d with h|h|h
  · rw [a.join_left b conv r p t (Nat.le_of_lt h),
        a.join_left b conv r p t (i:=i+1) h]
    exact s.orientedEntry_links _ hs (a.inside t ht) h
  · subst i
    rw [(a.bridge b conv r p t).1,(a.bridge b conv r p t).2]
    exact cross t ht
  · rw [a.join_right b conv r p t h,a.join_right b conv r p t (i:=i+1) (by omega),
        show i+1-(s.d+1) = i-(s.d+1)+1 by omega]
    exact q.orientedEntry_links _ hq (b.inside t ht) (by omega)

end MISR.Walk.Overlay.Strip.Chart
