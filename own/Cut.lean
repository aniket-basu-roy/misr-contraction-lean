module
public import LineCore

/-!
# Cutting a finite orbit at a common residue

The endpoints 0 and n always delimit the list. The interior boundary j
is cut exactly when j % m = k. A chunk consists of cells in [lo,lo+width).
All computations here are on natural numbers, after orbit termination.
-/
@[expose] public section
namespace MISR.Walk.Marked

structure Chunk (n m k : Nat) where
  lo : Nat
  width : Nat
  positive : 0 < width
  bound : lo + width ≤ n
  left : lo = 0 ∨ lo % m = k
  right : lo + width = n ∨ (lo + width) % m = k
  intact : ∀ j, lo < j → j < lo + width → j % m ≠ k

namespace Chunk
variable {n m k : Nat}

/-- No complete residue period can occur strictly inside a chunk. -/
theorem small (c : Chunk n m k) (hm : 0 < m) (hk : k < m) : c.width ≤ m := by
  apply Nat.le_of_not_gt
  intro long
  rcases c.left with z|cut
  · by_cases e : k = 0
    · exact c.intact m (by omega) (by omega) (by rw [e,Nat.mod_self])
    · exact c.intact k (by omega) (by omega) (Nat.mod_eq_of_lt hk)
  · exact c.intact (c.lo+m) (by omega) (by omega) (by rw [Nat.add_mod_right,cut])

/-- The first positive residue boundary strictly after cell i is
k + m * ((i + m - k) / m). Intersect its period with [0,n). -/
def atCell (hm : 0 < m) (hk : k < m) (i : Fin n) : Chunk n m k :=
  let q := (i.val + m - k) / m
  let v := k + m*q
  let l := v - m
  let t := min n v
  have p : (i.val + m - k) % m + m*q = i.val + m - k :=
    Nat.mod_add_div _ _
  have r := Nat.mod_lt (i.val + m - k) hm
  have lo : l ≤ i.val := by unfold l v; omega
  have hi : i.val < t := by unfold t v; omega
  have last : v % m = k := by
    unfold v
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  have total : l + (t-l) = t := by omega
  { lo := l
    width := t-l
    positive := by omega
    bound := by rw [total]; exact Nat.min_le_left _ _
    left := by
      by_cases z : v < m
      · exact Or.inl (Nat.sub_eq_zero_of_le (Nat.le_of_lt z))
      · exact Or.inr ((Nat.mod_eq_sub_mod (Nat.le_of_not_gt z)).symm.trans last)
    right := by
      rw [total]
      rcases Nat.le_total n v with a|a
      · exact Or.inl (Nat.min_eq_left a)
      · exact Or.inr (by rw [show t = v from Nat.min_eq_right a,last])
    intact := by
      intro j jl jt cut
      rw [total] at jt
      have jv := Nat.lt_of_lt_of_le jt (Nat.min_le_right _ _)
      have pj := Nat.mod_add_div j m
      rw [cut] at pj
      unfold l v at jl
      unfold v at jv
      rcases Nat.lt_or_ge (j/m) q with a|a
      · have h := Nat.mul_le_mul_left m a
        rw [Nat.mul_succ] at h
        omega
      · have h := Nat.mul_le_mul_left m a
        omega }

theorem contains (hm : 0 < m) (hk : k < m) (i : Fin n) :
    (atCell hm hk i).lo ≤ i.val ∧ i.val < (atCell hm hk i).lo + (atCell hm hk i).width := by
  have p := Nat.mod_add_div (i.val + m - k) m
  have r := Nat.mod_lt (i.val + m - k) hm
  simp only [atCell]
  omega

theorem cover (hm : 0 < m) (hk : k < m) {i : Nat} (hi : i < n) :
    ∃ c : Chunk n m k, ∃ j, j < c.width ∧ c.lo + j = i := by
  let c := atCell hm hk (⟨i,hi⟩ : Fin n)
  have h : c.lo ≤ i ∧ i < c.lo + c.width := contains hm hk ⟨i,hi⟩
  exact ⟨c,i-c.lo,by omega,by omega⟩

theorem unique (c d : Chunk n m k) {i j : Nat}
    (hi : i < c.width) (hj : j < d.width) (eq : c.lo+i = d.lo+j) : c = d := by
  have l : c.lo = d.lo := by
    rcases Nat.lt_trichotomy c.lo d.lo with a|a|a
    · exact False.elim (c.intact d.lo a (by omega) (d.left.resolve_left (by omega)))
    · exact a
    · exact False.elim (d.intact c.lo a (by omega) (c.left.resolve_left (by omega)))
  have w : c.width = d.width := by
    have b := c.bound
    have b' := d.bound
    rcases Nat.lt_trichotomy c.width d.width with a|a|a
    · exact False.elim (d.intact _ (by omega) (by omega)
        (c.right.resolve_left (by omega)))
    · exact a
    · exact False.elim (c.intact _ (by omega) (by omega)
        (d.right.resolve_left (by omega)))
  cases c; cases d; simp_all only

theorem adjacent (c d : Chunk n m k) {i j : Nat}
    (hi : i < c.width) (hj : j < d.width) (step : c.lo+i+1 = d.lo+j) :
    c ≠ d ↔ (c.lo+i+1) % m = k := by
  constructor
  · intro ne
    have last : i+1 = c.width := by
      by_cases inside : i+1 < c.width
      · exact False.elim (ne (c.unique d inside hj (by omega)))
      · omega
    have lim := d.bound
    rw [Nat.add_assoc,last]
    exact c.right.resolve_left (by omega)
  · intro cut eq
    subst d
    exact c.intact _ (by omega) (by omega) cut

def emit (hm : 0 < m) (hk : k < m) (i : Fin n) : Option (Chunk n m k) :=
  let c := atCell hm hk i
  if c.lo = i.val then some c else none

def table (n : Nat) (hm : 0 < m) (hk : k < m) : List (Chunk n m k) :=
  (List.finRange n).filterMap (emit hm hk)

theorem listed (hm : 0 < m) (hk : k < m) (c : Chunk n m k) : c ∈ table n hm hk := by
  have lim := c.bound
  have pos := c.positive
  let i : Fin n := ⟨c.lo,by omega⟩
  let d := atCell hm hk i
  have h : d.lo ≤ c.lo ∧ c.lo < d.lo + d.width := contains hm hk i
  have same : atCell hm hk i = c :=
    d.unique c (i:=c.lo-d.lo) (j:=0) (by omega) pos (by omega)
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange _,by simp [emit,same,i]⟩

theorem nodup (n : Nat) (hm : 0 < m) (hk : k < m) : (table n hm hk).Nodup := by
  have index (i : Fin n) (c : Chunk n m k) (e : emit hm hk i = some c) :
      c.lo = i.val := by
    simp only [emit] at e
    split at e
    · next h => rw [← Option.some.inj e]; exact h
    · contradiction
  refine List.Pairwise.filterMap (emit hm hk) ?_ (List.nodup_finRange n)
  intro i j ne c hc d hd eq
  subst d
  exact ne (Fin.ext ((index i c hc).symm.trans (index j c hd)))

theorem finite (n : Nat) (hm : 0 < m) (hk : k < m) :
    ∃ cs : List (Chunk n m k), ∀ c, c ∈ cs := ⟨table n hm hk,listed hm hk⟩

end Chunk
end MISR.Walk.Marked
