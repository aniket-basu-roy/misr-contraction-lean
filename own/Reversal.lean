module
public import Geometry

/-!
# Orientation and switches in an opened path
Reversing a run leaves its physical cells and phase permission intact.
Switches follow from the primitive traversals and the constructed return
pairs, even for primitive traversals with no edges.
-/
@[expose] public section
namespace MISR.Walk.Opened
variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {w : Word C} {S : System X C K m A M F}

private theorem chain_last (part : Nat → Word C) (jump : Nat → C × C) (a n : Nat) :
    chain part jump a (n+1) =
      chain part jump a n ++ jump (a+n) :: part (a+n+1) := by
  induction n generalizing a with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, ih (a+1), chain.eq_2 part jump a n]
    simp only [List.append_assoc, List.cons_append, show a+1+n = a+(n+1) by omega]

private theorem back_append (v w : Word C) : back (v ++ w) = back w ++ back v := by
  simp [back]

private theorem back_cons (e : C × C) (v : Word C) :
    back (e :: v) = back v ++ [e.swap] := by
  simp [back]

namespace Run
variable (R : Run S)

def flip : Run S := { R with rev := !R.rev }

theorem flip_point {a b : Nat} (align : a+b = R.n) : R.flip.point b = R.point a := by
  have order := R.order
  unfold n at align
  have cells : R.flip.cell b = R.cell a := by
    cases h : R.rev <;> simp [cell,flip,h] <;> omega
  unfold point
  rw [cells]
  rfl

theorem flip_part {a b : Nat} (align : a+b = R.n) : R.flip.part b = back (R.part a) := by
  unfold part
  rw [R.flip_point align]
  cases h : R.rev <;> simp [flip,h,back_back]

theorem flip_jump {a b : Nat} (align : a+b+1 = R.n) :
    R.flip.jump b = (R.jump a).swap := by
  unfold jump entry exit
  rw [R.flip_point (a:=a+1) (b:=b) (by omega), R.flip_point (a:=a) (b:=b+1) (by omega)]
  simp [flip]

private theorem flip_chain {a b n : Nat} (align : a+b+n = R.n) :
    chain R.flip.part R.flip.jump b n = back (chain R.part R.jump a n) := by
  induction n generalizing a b with
  | zero => exact R.flip_part (by omega)
  | succ n ih =>
    rw [chain_last R.flip.part R.flip.jump b n, chain.eq_2 R.part R.jump a n,
      ih (a:=a+1) (b:=b) (by omega), R.flip_jump (a:=a) (b:=b+n) (by omega),
      R.flip_part (a:=a) (b:=b+n+1) (by omega), back_append, back_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem flip_path : R.flip.path = back R.path :=
  R.flip_chain (a:=0) (b:=0) (n:=R.n) (by omega)

theorem flip_contains (sub : R.contains w) : R.flip.contains (back w) := by
  obtain ⟨x,y,h⟩ := sub
  exact ⟨back y, back x, by rw [R.flip_path,h,back_append,back_append,List.append_assoc]⟩

end Run

theorem System.offers_back (S : System X C K m A M F) {i : Nat} (hw : S.offers i w) :
    S.offers i (back w) := by
  obtain ⟨R,permits,sub⟩ := hw
  exact ⟨R.flip,permits,R.flip_contains sub⟩

/-- Check switches after a specified initial copy, ignoring the mate lookup. -/
private def fromCopy (opp : C → C) : C → Word C → Prop
  | _, [] => True
  | t, e :: v => e.1 = opp t ∧ fromCopy opp e.2 v

private theorem follows_join {u : Word C} {t : C} (h : Follows M t u)
    (e : C × C) (last : terminal M t u = e.1) (next : fromCopy M.opp e.2 w) :
    fromCopy M.opp t (u ++ e :: w) := by
  induction u generalizing t with
  | nil => exact ⟨last.symm,next⟩
  | cons f u ih =>
    simp only [Follows] at h
    exact ⟨h.1,ih h.2.2 last⟩

private theorem follows_from {t : C} (h : Follows M t w) : fromCopy M.opp t w := by
  induction w generalizing t with
  | nil => exact True.intro
  | cons f u ih =>
    simp only [Follows] at h
    exact ⟨h.1,ih h.2.2⟩

private theorem switches_from {opp : C → C} {t : C} (h : fromCopy opp t w) :
    Switches opp w := by
  induction w generalizing t with
  | nil => exact True.intro
  | cons e w ih =>
    cases w with
    | nil => exact True.intro
    | cons f w =>
      simp only [fromCopy] at h
      exact ⟨h.2.1.symm,ih ⟨h.2.1,h.2.2⟩⟩

private theorem cut_from {opp : C → C} {t : C} {x y : Word C} (h : fromCopy opp t (x ++ (w ++ y))) :
    ∃ s, fromCopy opp s w := by
  induction x generalizing t with
  | nil =>
    refine ⟨t, ?_⟩
    simp only [List.nil_append] at h
    induction w generalizing t with
    | nil => exact True.intro
    | cons f w ih =>
      simp only [List.cons_append, fromCopy] at h
      exact ⟨h.1,ih h.2⟩
  | cons f x ih =>
    simp only [List.cons_append, fromCopy] at h
    exact ih h.2

namespace Run
variable (R : Run S)

private theorem chain_from (i j : Nat) (ok : i+j ≤ R.n) :
    fromCopy M.opp (R.entry i) (chain R.part R.jump i j) := by
  induction j generalizing i with
  | zero => exact follows_from (R.data i (by omega)).2.2.1
  | succ j ih =>
    have data := R.data i (by omega)
    rw [chain]
    exact follows_join data.2.2.1 (R.jump i) data.2.2.2.1 (ih (i+1) (by omega))

theorem path_switches : Switches M.opp R.path :=
  switches_from (R.chain_from 0 R.n (by omega))

theorem contains_switches (sub : R.contains w) : Switches M.opp w := by
  obtain ⟨x,y,h⟩ := sub
  have start : fromCopy M.opp (R.entry 0) R.path := R.chain_from 0 R.n (by omega)
  rw [h] at start
  obtain ⟨_,part⟩ := cut_from start
  exact switches_from part

end Run

theorem System.offers_switches (S : System X C K m A M F) {i : Nat} (hw : S.offers i w) :
    Switches M.opp w := by
  obtain ⟨R,_,sub⟩ := hw
  exact R.contains_switches sub

end MISR.Walk.Opened
