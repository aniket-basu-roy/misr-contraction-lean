module
public import SpliceChart

/-! # Reversing the order and ports of a row list, and indexing a splice -/
@[expose] public section
namespace MISR.Walk.Overlay.Strip
variable {X P : Type} [LE X] (s q : Strip X P X)

def joinSide (i : Nat) : Bool := decide (s.d < i)

/-- The left list is traversed toward slot r, the right away from p. -/
def joinRow (r p : Bool) (i : Nat) : Nat :=
  if s.joinSide i then
    if p then q.d - (i - (s.d+1)) else i - (s.d+1)
  else if r then i else s.d-i

theorem join_le (r p : Bool) {i : Nat} (hi : i ≤ s.d+1+q.d) :
    s.joinRow q r p i ≤ (if s.joinSide i then q.d else s.d) := by
  unfold joinRow joinSide
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem join_inj (r p : Bool) {i j : Nat}
    (hi : i ≤ s.d+1+q.d) (hj : j ≤ s.d+1+q.d)
    (same : s.joinSide i = s.joinSide j)
    (row : s.joinRow q r p i = s.joinRow q r p j) : i = j := by
  unfold joinRow at row
  rw [same] at row
  have he : s.d < i ↔ s.d < j := by
    have g := congrArg (fun b => b = true) same
    simpa [joinSide] using g
  unfold joinSide at row
  simp only [decide_eq_true_eq] at row
  split at row <;> split at row <;> omega

theorem join_onto (r p side : Bool) (j : Nat) (hj : j ≤ (if side then q.d else s.d)) :
    ∃ i, i ≤ s.d+1+q.d ∧ s.joinSide i = side ∧ s.joinRow q r p i = j := by
  cases side with
  | false =>
    change j ≤ s.d at hj
    let i := if r then j else s.d - j
    have hi : i ≤ s.d := by dsimp [i]; split <;> omega
    have h : s.joinSide i = false := by simp [joinSide, Nat.not_lt.mpr hi]
    refine ⟨i, by omega,h,?_⟩
    rw [joinRow,h]
    cases r <;> simp [i] <;> omega
  | true =>
    change j ≤ q.d at hj
    let i := s.d+1+(if p then q.d-j else j)
    have hi : s.d < i ∧ i ≤ s.d+1+q.d := by dsimp [i]; split <;> omega
    have h : s.joinSide i = true := by simp [joinSide,hi.1]
    refine ⟨i,hi.2,h,?_⟩
    rw [joinRow,h]
    cases p <;> simp [i] <;> omega


def orientedEntry (rev : Bool) (u : X) (i : Nat) :=
  if rev then flip (s.entry u (s.d-i)) else s.entry u i

theorem orientedEntry_links (rev : Bool) {M : Copy P X → Option (Copy P X)}
    (h : s.Linked M) {u : X} (hu : s.dom u) {i : Nat} (hi : i < s.d) :
    M (flip (s.orientedEntry rev u i)) = some (s.orientedEntry rev u (i+1)) ∧
    M (s.orientedEntry rev u (i+1)) = some (flip (s.orientedEntry rev u i)) := by
  cases rev with
  | false => exact h u hu i hi
  | true =>
    have link := h u hu (s.d-(i+1)) (by omega)
    rw [show s.d-(i+1)+1 = s.d-i by omega] at link
    simp only [orientedEntry,ite_true,flip_flip]
    exact link.symm

theorem orientedEntry_start (rev : Bool) (u : X) :
    s.orientedEntry rev u 0 = s.tip rev u := by
  cases rev <;> rfl

theorem orientedEntry_finish (rev : Bool) (u : X) :
    flip (s.orientedEntry rev u s.d) = s.tip (!rev) u := by
  cases rev with
  | false => rfl
  | true =>
    simp only [orientedEntry,ite_true,flip_flip,Nat.sub_self]
    rfl

end MISR.Walk.Overlay.Strip
