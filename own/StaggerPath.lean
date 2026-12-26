module
public import StaggerFlag

/-! # An installed path uses at most one new edge

Index edges by their preceding row. A restriction has no exceptional
index in its edge range. In a splice the only exception is the last
row of the first list. This counts occurrences, even after reversing
a list or extracting a factor of its complete traversal.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {X P : Type} [LE X] [Std.IsLinearOrder X] {N : Nat}
    {mate : Copy P X → Option (Copy P X)}

namespace Parts

/-- Retrieve the old matching on every edge other than the bridge.
The index of a possible bridge is independent of the parameter. -/
theorem build_old (L : Layer X P X N mate) (D : X → Prop) (two : Bool) (idx : Bool → Fin N)
    (cyc : Bool) (M : Copy P X → Option (Copy P X))
    (chart : ∀ r, Strip.Chart (L.rows (idx r)) D) (conv : ConvexI D) (s : Bool → Bool)
    (links : ∀ r, (L.rows (idx r)).Linked M)
    (cross : two = true → ∀ t, D t →
      M ((L.rows (idx false)).tip (s false) ((chart false).toOld t)) =
        some ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) ∧
      M ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) =
        some ((L.rows (idx false)).tip (s false) ((chart false).toOld t)))
    (path : two = true → cyc = false) :
    let a := (build L D two idx cyc M chart conv s links cross path).strip
    ∀ t, a.dom t → ∀ i, i < a.d → i ≠ (L.rows (idx false)).d →
      mate (flip (a.entry t i)) = some (a.entry t (i+1)) := by
  cases two with
  | false =>
    intro a t ht i hi _
    exact (L.links (idx false) _ ((chart false).inside t ht) i hi).1
  | true =>
    let l := L.rows (idx false)
    let q := L.rows (idx true)
    let u := chart false
    let v := chart true
    intro a t ht i hi ne
    change i < l.d+1+q.d at hi
    change i ≠ l.d at ne
    change D t at ht
    change mate (flip ((u.join v conv (s false) (s true)).entry t i)) =
      some ((u.join v conv (s false) (s true)).entry t (i+1))
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · rw [u.join_left v _ _ _ t (Nat.le_of_lt h),u.join_left v _ _ _ t (i:=i+1) h]
      exact (l.orientedEntry_links _ (L.links (idx false)) (u.inside t ht) h).1
    · rw [u.join_right v _ _ _ t h,u.join_right v _ _ _ t (i:=i+1) (Nat.lt_succ_of_lt h),
          show i+1-(l.d+1) = i-(l.d+1)+1 by omega]
      exact (q.orientedEntry_links _ (L.links (idx true)) (v.inside t ht)
        (show i-(l.d+1) < q.d by omega)).1

end Parts

namespace Plan.Round

variable {J : Type} {m : Nat} {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B)

private theorem appendHits {C : Type} (f : Classifier C) (x y : Word C) :
    hits f (x ++ y) = hits f x + hits f y := by
  simp only [← Phase.filter_hits, List.filter_append, List.length_append]

theorem flag_back (w : Word (Copy P X)) : hits R.flag (back w) = hits R.flag w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [show back (e :: w) = back w ++ [e.swap] by simp [back],appendHits,ih]
    simp [hits,R.flag_swap,Nat.add_comm]

private theorem row_hits (c : Nat → Copy P X) (j d : Nat)
    (old : ∀ i, i < d → i ≠ j → mate (flip (c i)) = some (c (i+1))) :
    hits R.flag (rowWord (matchOf R.next) c d) ≤ if j < d then 1 else 0 := by
  induction d with
  | zero => simp [rowWord,hits]
  | succ d ih =>
    specialize ih (fun i h => old i (by omega))
    rw [show rowWord (matchOf R.next) c (d+1) =
        rowWord (matchOf R.next) c d ++ [(flip (c d),c (d+1))] by
          simp [rowWord,List.range_succ,matchOf],appendHits,hits,hits]
    by_cases e : d = j
    · subst j
      simp only [Nat.lt_irrefl,ite_false] at ih
      split <;> split <;> omega
    · rw [R.flag_old _ _ (old d (by omega) e)]
      simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
      split at ih <;> split <;> omega

private theorem emitted_hits (k : Fin m) (W : Permissions J X P m N)
    (b : R.Addr k) :
    let a := (R.emit k W b).parts.strip
    ∀ t, a.dom t → ∀ r, hits R.flag (outward (matchOf R.next) (a.entry t) a.d r) ≤ 1 := by
  intro a t ht r
  have g : ∃ j, ∀ i, i < a.d → i ≠ j →
      mate (flip (a.entry t i)) = some (a.entry t (i+1)) := by
    unfold a at *
    cases b with
    | inl w =>
      exact ⟨_,Parts.build_old (L k.val) (R.region k w) (two k w) (idx k w)
        (R.cyclic k w) R.next (R.chart k w) (R.region_convex k w) (endSlot k w)
        (fun r => R.links k (idx k w r)) (R.bridge k w) (R.double_path k w) t ht⟩
    | inr z =>
      exact ⟨a.d, fun i hi _ =>
        ((L k.val).links z.val.idx t ((R.uncut k z).inside t ht) i hi).1⟩
  obtain ⟨j,old⟩ := g
  have bound := Nat.le_trans (R.row_hits _ j _ old) (show (if j < a.d then 1 else 0) ≤ 1 by
    split <;> omega)
  cases r with
  | false => exact bound
  | true => simp only [outward,ite_true,R.flag_back]; exact bound

variable (W : Permissions J X P m N) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed W out)
include h

theorem path_hits (k : Fin m) {w : Word (Copy P X)} (g : (out k.val).pathOffer w) :
    hits R.flag w ≤ 1 := by
  obtain ⟨i,_,t,ht,r,x,y,eq⟩ := g
  obtain ⟨j,rows,_⟩ := (h k).2.2.2.2 i ⟨t,ht⟩
  rw [rows] at ht eq
  have bound : hits R.flag (outward (matchOf R.next) (((R.rebuilt k W).rows j).entry t)
      ((R.rebuilt k W).rows j).d r) ≤ 1 :=
    R.emitted_hits k W ((R.addresses k).get j) t ht r
  rw [eq,appendHits,appendHits] at bound
  omega

/-- A cyclic list of the previous layer with a live row survives
unchanged, ruling out every such row at a path-only vertex. -/
theorem path_old (k : Fin m) {v : P × X} (g : (out k.val).pathOnly v) :
    (L k.val).pathOnly v := by
  intro i d t a
  cases e : ((L k.val).rows i).cyclic with
  | false => rfl
  | true =>
    obtain ⟨j,rows,_⟩ := R.cycle_unchanged W out h k i e ⟨t,a.2.1⟩
    have f := g j d t (by unfold Layer.rowAt; rw [rows]; exact a)
    rw [rows,e] at f
    contradiction

end Plan.Round
end MISR.Walk.Overlay
