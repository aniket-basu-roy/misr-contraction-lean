module
public import Span

/-!
# Both directions of a row path

At position i the oriented entry copy is c i. The path uses its opposite
copy to leave the row, and enters the next row on c (i+1). A one-row
path has zero edges and still has two oriented ends.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {C : Type}

def rowWord (M : Matching C) (c : Nat → C) (d : Nat) : Word C :=
  (List.range d).map (fun i => (M.opp (c i), c (i+1)))

def endCopy (M : Matching C) (c : Nat → C) (d : Nat) (r : Bool) :=
  if r then M.opp (c d) else c 0

def outward (M : Matching C) (c : Nat → C) (d : Nat) (r : Bool) :=
  if r then back (rowWord M c d) else rowWord M c d

theorem outward_length (M : Matching C) (c : Nat → C) (d : Nat) (r : Bool) :
    (outward M c d r).length = d := by
  cases r <;> simp [outward, back_length, rowWord]

private theorem append_last {M : Matching C} {t b : C} {v : Word C}
    (path : Follows M t v) (mate : M.mate (terminal M t v) = some b) :
    Follows M t (v ++ [(terminal M t v,b)]) ∧
      terminal M t (v ++ [(terminal M t v,b)]) = M.opp b := by
  induction v generalizing t with
  | nil => exact ⟨⟨rfl,mate,True.intro⟩,rfl⟩
  | cons e v ih =>
    obtain ⟨h,h'⟩ := ih path.2.2 mate
    exact ⟨⟨path.1,path.2.1,h⟩,h'⟩

private theorem row_succ (M : Matching C) (c : Nat → C) (d : Nat) :
    rowWord M c (d+1) = rowWord M c d ++ [(M.opp (c d),c (d+1))] := by
  simp [rowWord,List.range_succ]

private theorem oriented_path {M : Matching C} {c : Nat → C} {d : Nat}
    (inv : ∀ a, M.opp (M.opp a) = a)
    (mate : ∀ i, i < d → M.mate (M.opp (c i)) = some (c (i+1)) ∧
      M.mate (c (i+1)) = some (M.opp (c i))) (r : Bool) :
    Follows M (endCopy M c d r) (outward M c d r) ∧
    terminal M (endCopy M c d r) (outward M c d r) = endCopy M c d (!r) := by
  induction d with
  | zero =>
    cases r
    · exact ⟨True.intro,rfl⟩
    · exact ⟨True.intro,inv _⟩
  | succ d ih =>
    obtain ⟨path,last⟩ := ih (fun i h => mate i (by omega))
    obtain ⟨up,down⟩ := mate d (by omega)
    cases r with
    | false =>
      change terminal M (c 0) (rowWord M c d) = M.opp (c d) at last
      change Follows M (c 0) (rowWord M c d) at path
      rw [← last] at up
      have h := append_last path up
      rw [last, ← row_succ] at h
      exact h
    | true =>
      have e : outward M c (d+1) true =
          (c (d+1),M.opp (c d)) :: outward M c d true := by
        simp [outward, row_succ, back]
      rw [e]
      exact ⟨⟨(inv _).symm, by rw [show M.opp (endCopy M c (d+1) true) = c (d+1) from inv _]; exact down,path⟩,last⟩

theorem outward_follows {M : Matching C} {c : Nat → C} {d : Nat}
    (inv : ∀ a, M.opp (M.opp a) = a)
    (mate : ∀ i, i < d → M.mate (M.opp (c i)) = some (c (i+1)) ∧
      M.mate (c (i+1)) = some (M.opp (c i))) (r : Bool) :
    Follows M (endCopy M c d r) (outward M c d r) :=
  (oriented_path inv mate r).1

theorem outward_terminal {M : Matching C} {c : Nat → C} {d : Nat}
    (inv : ∀ a, M.opp (M.opp a) = a)
    (mate : ∀ i, i < d → M.mate (M.opp (c i)) = some (c (i+1)) ∧
      M.mate (c (i+1)) = some (M.opp (c i))) (r : Bool) :
    terminal M (endCopy M c d r) (outward M c d r) = endCopy M c d (!r) :=
  (oriented_path inv mate r).2

theorem source_row {M : Matching C} {c : Nat → C} {d : Nat} {r : Bool}
    {e : C × C} (h : e ∈ outward M c d r) :
    ∃ i, i ≤ d ∧ (e.1 = c i ∨ e.1 = M.opp (c i)) := by
  cases r with
  | false =>
    change e ∈ rowWord M c d at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨i,Nat.le_of_lt (List.mem_range.mp hi),Or.inr rfl⟩
  | true =>
    change e ∈ back (rowWord M c d) at h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
    exact ⟨i+1,List.mem_range.mp hi,Or.inl rfl⟩

end MISR.Walk.Overlay
