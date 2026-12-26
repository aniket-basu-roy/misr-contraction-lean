module
public import ClockChecks
@[expose] public section

/-! A contiguous factor disjoint from the forbidden jumps fits into one
native phase. Subruns keep the original grid, seed, and traversal direction. -/
namespace MISR.Walk.Opened.Run

variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : System X C K m A M F}

private theorem sidesOfJump {l r u : Word C} {e : C × C}
    (sub : ∃ x y, l ++ e :: r = x ++ (u ++ y)) (miss : e ∉ u) :
    (∃ x y, l = x ++ (u ++ y)) ∨ (∃ x y, r = x ++ (u ++ y)) := by
  obtain ⟨x,y,h⟩ := sub
  rcases List.append_eq_append_iff.mp h.symm with ⟨b,hb,ht⟩ | ⟨b,_,ht⟩
  · rcases List.append_eq_append_iff.mp ht with ⟨c,hc,_⟩ | ⟨c,hc,hr⟩
    · exact .inl ⟨x,c,by rw [hb,hc]⟩
    · cases c with
      | nil => exact .inl ⟨x,[],by simpa [hc] using hb⟩
      | cons f c =>
        have he := (List.cons.inj hr).1
        exact False.elim (miss (by simp [hc,he]))
  · cases b with
    | nil =>
      cases u with
      | nil => exact .inr ⟨[],r,rfl⟩
      | cons f u =>
        have he := (List.cons.inj ht).1
        exact False.elim (miss (by simp [he]))
    | cons f b => exact .inr ⟨b,y,(List.cons.inj ht).2⟩

private theorem cutChain (part : Nat → Word C) (jump : Nat → C × C)
    (a n j : Nat) (lt : j < n) :
    chain part jump a n = chain part jump a j ++
      jump (a+j) :: chain part jump (a+j+1) (n-j-1) := by
  induction j generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [chain]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [chain]
      rw [ih (a+1) n (by omega),List.append_assoc,
        List.cons_append,show a+1+j = a+(j+1) by omega,show n+1-(j+1)=n-j by omega]

private theorem trimJumps (part : Nat → Word C) (jump : Nat → C × C)
    (a n : Nat) {u : Word C} (sub : ∃ x y, chain part jump a n = x ++ (u ++ y)) :
    ∃ b t, a ≤ b ∧ b+t ≤ a+n ∧
      (∃ x y, chain part jump b t = x ++ (u ++ y)) ∧
      ∀ j, j < t → jump (b+j) ∈ u := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases all : ∀ j, j < n → jump (a+j) ∈ u
    · exact ⟨a,n,le_rfl,le_rfl,sub,all⟩
    push Not at all
    obtain ⟨j,lt,miss⟩ := all
    rw [cutChain part jump a n j lt] at sub
    rcases sidesOfJump sub miss with left|right
    · obtain ⟨b,t,hb,ht,g⟩ := ih j lt a left
      exact ⟨b,t,hb,by omega,g⟩
    · obtain ⟨b,t,hb,ht,g⟩ := ih (n-j-1) (by omega) (a+j+1) right
      exact ⟨b,t,by omega,by omega,g⟩

private theorem subrun (Q : Run S) (a t : Nat) (lim : a+t ≤ Q.n) :
    ∃ R : Run S, R.b = Q.b ∧ R.n = t ∧
      R.path = chain Q.part Q.jump a t ∧ ∀ j, R.jump j = Q.jump (a+j) := by
  have ord := Q.order
  have stop := Q.stop
  unfold n at lim
  let R : Run S := { Q with
    lo := if Q.rev then Q.hi-(a+t) else Q.lo+a
    hi := if Q.rev then Q.hi-a else Q.lo+a+t
    order := by split <;> omega
    stop := by split <;> omega }
  have len : R.n = t := by unfold n; dsimp only [R]; split <;> omega
  have cells (j : Nat) : R.cell j = Q.cell (a+j) := by
    unfold cell
    dsimp only [R]
    split <;> omega
  have points (j : Nat) : R.point j = Q.point (a+j) := by
    rw [point,cells]; rfl
  have parts (j : Nat) : R.part j = Q.part (a+j) := by
    rw [part,points]; rfl
  have jumps (j : Nat) : R.jump j = Q.jump (a+j) := by
    simp only [jump,entry,exit,points,Nat.add_assoc]; rfl
  have shift (j d : Nat) : chain R.part R.jump j d = chain Q.part Q.jump (a+j) d := by
    induction d generalizing j with
    | zero => exact parts j
    | succ d ih =>
      simp only [chain]
      rw [parts,jumps,ih,Nat.add_assoc]
  exact ⟨R,rfl,len,by rw [path,len,shift,Nat.add_zero],jumps⟩

/-- A factor may begin or end inside a primitive word. Only the jumps inside
the factor need avoid the native residue, even at exact phase endpoints. -/
theorem offer_of_safe (Q : Run S) {k : Nat} (hk : k < (S.family Q.b).size)
    (active : k ≠ S.omitted Q.b) {u : Word C} (sub : Q.contains u)
    (safe : ∀ e ∈ u, F e = true → S.label e % (S.family Q.b).size ≠ k) :
    S.offers ((S.family Q.b).atIdx k) u := by
  obtain ⟨a,t,_,lim,crop,inside⟩ := trimJumps Q.part Q.jump 0 Q.n sub
  rw [Nat.zero_add] at lim
  obtain ⟨R,b,len,pathEq,jumps⟩ := Q.subrun a t lim
  refine ⟨R,?_,by rw [contains,pathEq]; exact crop⟩
  unfold permits
  rw [b]
  refine ⟨k,hk,rfl,active,(zone_iff R.order).mpr ?_⟩
  intro j lo hi
  have ord := R.order
  have hit : ∃ i, i < R.n ∧ S.label (R.jump i) = j := by
    cases rev : R.rev with
    | false =>
      have lt : j-R.lo-1 < R.n := by unfold n; omega
      exact ⟨_,lt,by rw [R.jump_label _ lt]; simp only [cell,rev,Bool.false_eq_true,↓reduceIte]; omega⟩
    | true =>
      have lt : R.hi-j < R.n := by unfold n; omega
      exact ⟨_,lt,by rw [R.jump_label _ lt]; simp only [cell,rev,↓reduceIte]; omega⟩
  obtain ⟨i,lt,e⟩ := hit
  rw [← e]
  exact safe _ (by rw [jumps]; exact inside i (lt.trans_eq len)) (R.flagged i lt)

end MISR.Walk.Opened.Run
