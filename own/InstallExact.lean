module
public import InstallCounts
public import InstallEdges

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

variable [Std.IsLinearOrder X] (W : Permissions J X P m N)
    {M : Nat} (out : Nat → Layer X P X M R.next) (h : R.Packed W out)
include h

/-- No live strip vanishes upon padding. A duplicate would violate
uniqueness of the very first row at any parameter on that strip. -/
theorem exact_size (k : Fin m) : size (out k.val) = (R.addresses k).length := by
  let f := fun i : R.Index k => ((h k).2.2.2.1 i).choose
  have eq (i : R.Index k) : (out k.val).rows (f i) = (R.rebuilt k W).rows i :=
    ((h k).2.2.2.1 i).choose_spec.1
  have inj (i j : R.Index k) (same : f i = f j) : i = j := by
    have rows : (R.rebuilt k W).rows i = (R.rebuilt k W).rows j := by
      rw [← eq i,← eq j,same]
    obtain ⟨t,ht⟩ := R.live k W i
    let v := (((R.rebuilt k W).rows i).entry t 0).1
    have a : (R.rebuilt k W).rowAt i 0 t v := ⟨Nat.zero_le _,ht,rfl⟩
    have b : (R.rebuilt k W).rowAt j 0 t v := by
      unfold Layer.rowAt
      rw [← rows]
      exact a
    exact ((R.rebuilt k W).row_unique a b).1
  let l := List.finRange (R.addresses k).length
  have nd : (l.map f).Nodup :=
    (List.nodup_finRange _).map f (fun i j ne e => ne (inj i j e))
  have sub : l.map f ⊆ liveIndices (fun i => ((out k.val).rows i).dom) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    apply (mem_liveIndices _ _).mpr
    rw [eq]
    exact R.live k W j
  have b := nd.length_le_of_subset sub
  rw [List.length_map,show l.length = (R.addresses k).length from List.length_finRange] at b
  exact Nat.le_antisymm (h k).1 b

theorem packed_edges (k : Fin m) (z w : Copy P X) :
    (out k.val).Primitive z w ↔ (R.rebuilt k W).Primitive z w := by
  constructor
  · rintro ⟨i,t,d,e⟩
    obtain ⟨j,g,_⟩ := (h k).2.2.2.2 i ⟨t,d⟩
    rw [g] at d e
    exact ⟨j,t,d,e⟩
  · rintro ⟨i,t,d,e⟩
    obtain ⟨j,g,_⟩ := (h k).2.2.2.1 i
    rw [← g] at d e
    exact ⟨j,t,d,e⟩

theorem after_decision (k : Fin m) {q : B.Key} {t : X} (cell : R.D.cell q t) :
    (out k.val).Primitive (q.1.piece.pair.tip false t) (q.1.piece.pair.tip true t) ↔
      R.D.Accept R.π q ∧ ∀ r, R.D.omitAt q r ≠ k :=
  (R.packed_edges W out h k _ _).trans (R.decision_edge k W cell)

theorem after_interior (k : Fin m) {a : Label J m N} {t : X} (both : Both (B:=B) a t) :
    (out k.val).Primitive ((B.pending a.1).pair.tip false t)
      ((B.pending a.1).pair.tip true t) ↔ ¬ (B.pending a.1).InternalAt a.2 k :=
  (R.packed_edges W out h k _ _).trans (R.interior_edge k W both)

end MISR.Walk.Overlay.Plan.Round

