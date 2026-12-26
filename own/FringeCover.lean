module
public import Cases

/-! # Elementary intervals covering the overlap outside U

A block meeting the overlap but failing selection is incomplete. Only
two such blocks are possible, and both are moving. We enumerate their
whole elementary intervals before clipping to the overlap.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind

theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

namespace Block
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {T : Auto X} {M : List X} {c : Complete X} {p k : Nat}
    (B : Block T M c p k)

/-- Translate a local index to an index of its full component orbit. -/
def cellAt (i : Fin B.cut.width) : Cell T M c :=
  ⟨B.part,⟨B.cut.lo+i.val,Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left i.isLt _) B.cut.bound⟩⟩

def cells : List (Cell T M c) := (List.finRange B.cut.width).map B.cellAt

theorem cells_length : B.cells.length = B.cut.width := by simp [cells]

theorem cells_iff (x : X) :
    (∃ E ∈ B.cells, E.owns x) ↔ ∃ i, i < B.cut.width ∧ B.grid.Own i x := by
  constructor
  · rintro ⟨E,he,hx⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact ⟨i.val,i.isLt,(B.own i.val x).mpr hx⟩
  · rintro ⟨i,hi,hx⟩
    let u : Fin B.cut.width := ⟨i,hi⟩
    exact ⟨B.cellAt u,List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩,(B.own i x).mp hx⟩

end Block

namespace Charts
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (actual : List {t // H.cell s t}) (res : Fin m)

/-- Exact list of all incomplete blocks in the moving part. -/
theorem incomplete_list :
    ∃ l : List (Block (A.line c) (A.marks c actual) c m res.val),
      l.Nodup ∧ l.length ≤ 2 ∧ ∀ b, b ∈ l ↔ A.Incomplete c actual res (.inl b) := by
  classical
  obtain ⟨l,nd,all⟩ := Block.finite (A.line c) (A.marks c actual) c
    (Nat.zero_lt_of_lt res.isLt) res.isLt
  let f := fun b => decide (A.Incomplete c actual res (.inl b))
  let u := l.filter f
  have exact_mem (b) : b ∈ u ↔ A.Incomplete c actual res (.inl b) := by
    simp [u,f,all]
  have unique : u.Nodup := nd.filter f
  refine ⟨u,unique,?_,exact_mem⟩
  suffices h : ∀ v : List (Block (A.line c) (A.marks c actual) c m res.val), v.Nodup →
      (∀ b ∈ v, A.Incomplete c actual res (.inl b)) → v.length ≤ 2 from
    h u unique (fun b => (exact_mem b).mp)
  rintro (_|⟨a,_|⟨b,_|⟨d,t⟩⟩⟩) nodup h
  · simp
  · simp
  · simp
  · have ha := h a (by simp)
    have hb := h b (by simp)
    have hd := h d (by simp)
    rcases A.incomplete_two c actual res ha hb hd with e|e|e <;>
      have eq := Sum.inl.inj e <;> simp [eq] at nodup

theorem overlap_cover :
    ∃ l : List (Cell (A.line c) (A.marks c actual) c), l.length ≤ 2*m ∧
      ∀ x, H.overlap s j x → ¬ A.U c actual res x → ∃ E ∈ l, E.owns x := by
  obtain ⟨l,_,two,mem⟩ := A.incomplete_list c actual res
  refine ⟨l.flatMap Block.cells,?_,?_⟩
  · apply Nat.le_trans (flat_bound l Block.cells m ?_) (Nat.mul_le_mul_right m two)
    intro b
    rw [Block.cells_length]
    exact A.size c actual res b
  · intro x hx out
    obtain ⟨b,hb,own,_⟩ := A.outside c actual res hx out
    obtain ⟨E,he,atx⟩ := (b.cells_iff x).mpr own
    exact ⟨E,List.mem_flatMap.mpr ⟨b,(mem b).mpr hb,he⟩,atx⟩

end Charts
end MISR.Walk.Marked
