module
public import RoundAudit

/-!
# Opened paths and the first two returns of a factor

A path consists of a primitive traversal for each elementary cell
and one return between neighboring cells. Index in traversal order.
-/
@[expose] public section
namespace MISR.Walk.Opened

def chain {C : Type} (part : Nat → Word C) (jump : Nat → C × C) :
    Nat → Nat → Word C
  | start, 0 => part start
  | start, n+1 => part start ++ (jump start :: chain part jump (start+1) n)

variable {C : Type} {F : Classifier C} {part : Nat → Word C} {jump : Nat → C × C}
    {a n : Nat} {w : Word C}

private theorem add_hits (F : Classifier C) (x y : Word C) :
    hits F (x ++ y) = hits F x + hits F y := by
  simp only [← Phase.filter_hits, List.filter_append, List.length_append]

theorem chain_hits
    (hp : ∀ i, a ≤ i → i ≤ a+n → hits F (part i) = 0)
    (hj : ∀ i, a ≤ i → i < a+n → F (jump i) = true) :
    hits F (chain part jump a n) = n := by
  induction n generalizing a with
  | zero => exact hp a (Nat.le_refl _) (by omega)
  | succ n ih =>
    rw [chain, add_hits, hp a (by omega) (by omega), hits, hj a (by omega) (by omega),
      ih (a := a+1) (fun i _ _ => hp i (by omega) (by omega))
        (fun i _ _ => hj i (by omega) (by omega))]
    simp [Nat.add_comm]

/-- Split before return number i, counting from zero, retaining the entire tail. -/
private theorem split_chain
    (hp : ∀ i, a ≤ i → i ≤ a+n → hits F (part i) = 0)
    (hj : ∀ i, a ≤ i → i < a+n → F (jump i) = true)
    (i : Nat) (hi : i < n) :
    ∃ x, hits F x = i ∧ chain part jump a n =
        x ++ jump (a+i) :: chain part jump (a+i+1) (n-i-1) := by
  induction i generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => exact ⟨part a, hp a (by omega) (by omega), by simp [chain]⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x, hx, eq⟩ := ih (a := a+1) (n := n)
        (fun j _ _ => hp j (by omega) (by omega))
        (fun j _ _ => hj j (by omega) (by omega)) (by omega)
      refine ⟨part a ++ jump a :: x, ?_, ?_⟩
      · rw [add_hits, hp a (by omega) (by omega), hits, hj a (by omega) (by omega), hx]
        simp [Nat.add_comm]
      · rw [chain, eq, List.append_assoc, List.cons_append,
          show a+1+i = a+(i+1) by omega, show n+1-(i+1) = n-i by omega]

private theorem aligned {x y u v : Word C} {e f : C × C}
    (eq : x ++ e :: y = u ++ f :: v) (count : hits F x = hits F u)
    (he : F e = true) (hf : F f = true) :
    x = u ∧ e = f ∧ y = v := by
  have left : x = u := by
    rcases List.append_eq_append_iff.mp eq with ⟨s,hs,hs'⟩ | ⟨s,hs,hs'⟩
    · cases s with
      | nil => simpa using hs.symm
      | cons g s =>
        have eg := (List.cons.inj hs').1
        rw [hs, add_hits, hits, ← eg, he] at count
        simp at count
    · cases s with
      | nil => simpa using hs
      | cons g s =>
        have fg := (List.cons.inj hs').1
        rw [hs, add_hits, hits, ← fg, hf] at count
        simp at count
  rw [left] at eq
  exact ⟨left, List.cons.inj (List.append_cancel_left eq)⟩

/-- The first two hits in an arbitrary factor enclose a complete primitive
traversal. All hits, including repeated physical occurrences, have the
indices in the original chain. -/
theorem chain_extract_pair
    (hp : ∀ i, i ≤ n → hits F (part i) = 0)
    (hj : ∀ i, i < n → F (jump i) = true)
    (sub : ∃ x y, chain part jump 0 n = x ++ (w ++ y))
    (multi : 2 ≤ hits F w) :
    ∃ i, i + hits F w ≤ n ∧
      (∀ j, (h : j < (w.filter F).length) → (w.filter F)[j] = jump (i+j)) ∧
      ∃ x y, hits F x = 0 ∧ w = x ++ jump i :: (part (i+1) ++ jump (i+1) :: y) := by
  obtain ⟨l,r,sub⟩ := sub
  have hp' : ∀ i, 0 ≤ i → i ≤ 0+n → hits F (part i) = 0 :=
    fun i _ h => hp i (by omega)
  have hj' : ∀ i, 0 ≤ i → i < 0+n → F (jump i) = true :=
    fun i _ h => hj i (by omega)
  have total := chain_hits hp' hj'
  rw [sub, add_hits, add_hits] at total
  have cut (i : Nat) (hi : i < n) :
      ∃ x, hits F x = i ∧ chain part jump 0 n =
        x ++ jump i :: chain part jump (i+1) (n-i-1) := by
    simpa only [Nat.zero_add] using split_chain hp' hj' i hi
  refine ⟨hits F l, by omega, ?_, ?_⟩
  · intro j h
    have lim : hits F l + j < n := by rw [Phase.filter_hits] at h; omega
    obtain ⟨x,hx,eq⟩ := cut _ lim
    have byIndex := congrArg (fun z : Word C => (z.filter F)[hits F l + j]?) (sub.symm.trans eq)
    simp only [List.filter_append, List.filter_cons_of_pos (hj _ lim)] at byIndex
    have ll := Phase.filter_hits F l
    have xl := (Phase.filter_hits F x).trans hx
    rw [List.getElem?_append_right (by omega),
      show hits F l + j - (l.filter F).length = j by omega,
      List.getElem?_append_left h, List.getElem?_eq_getElem h,
      List.getElem?_append_right (by omega),
      show hits F l + j - (x.filter F).length = 0 by omega, List.getElem?_cons_zero] at byIndex
    exact Option.some.inj byIndex
  · obtain ⟨x,e,s,hx,hzero,he,hcount⟩ := first_hit (show 0 < hits F w by omega)
    obtain ⟨y,f,z,hy,hzero',hf,_⟩ := first_hit (show 0 < hits F s by omega)
    obtain ⟨p,hp0,eq⟩ := cut (hits F l) (by omega)
    have split : (l ++ x) ++ e :: (y ++ f :: (z ++ r)) =
        p ++ jump (hits F l) :: chain part jump (hits F l+1) (n-hits F l-1) := by
      rw [← eq, sub, hx, hy]
      simp only [List.append_assoc, List.cons_append]
    obtain ⟨_,eEq,tail⟩ := aligned split
      (by rw [add_hits, hzero, hp0, Nat.add_zero]) he (hj _ (by omega))
    rw [show n-hits F l-1 = n-hits F l-2+1 by omega, chain] at tail
    obtain ⟨yEq,fEq,_⟩ := aligned tail
      (by rw [hzero', hp _ (by omega)]) hf (hj _ (by omega))
    exact ⟨x,z,hzero,by rw [hx, hy, eEq, yEq, fEq]⟩

theorem chain_extract
    (hp : ∀ i, i ≤ n → hits F (part i) = 0)
    (hj : ∀ i, i < n → F (jump i) = true)
    (sub : ∃ x y, chain part jump 0 n = x ++ (w ++ y))
    (multi : 2 ≤ hits F w) :
    ∃ i, i + hits F w ≤ n ∧
      (∀ j, (h : j < (w.filter F).length) → (w.filter F)[j] = jump (i+j)) ∧
      ∃ x y, w = x ++ (part (i+1) ++ y) := by
  obtain ⟨i,hi,read,x,y,_,eq⟩ := chain_extract_pair hp hj sub multi
  exact ⟨i,hi,read,x ++ [jump i],jump (i+1) :: y,by simp [eq]⟩

end MISR.Walk.Opened
