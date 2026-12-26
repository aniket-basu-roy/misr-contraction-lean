module
public import Combined

/-!
# Ordinary block count independent of the number of orbit steps

For a free point the weak comparison against any block start agrees with
the comparison against the leftmost mark of its component. Thus one test
per marked moving component suffices, no matter how many cuts are made.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {T : Auto X} {M : List X} {c : Complete X} {p k : Nat}

/-- A free point sees all the moving blocks of one component on the same side. -/
theorem Block.outside_side (B : Block T M c p k) (hp : 0 < p) (hk : k < p) {x : X}
    (outside : ¬ ∃ (D : Block T M c p k) (i : Nat), i < D.cut.width ∧ D.grid.Own i x) :
    B.grid.z 0 ≤ x ↔ B.part.a ≤ x := by
  have bound := B.cut.bound
  have pos := B.cut.positive
  have begin := (B.part.union_iff c (B.grid.z 0)).mp
    ⟨B.cut.lo+0,by omega,(B.own 0 _).mp (B.grid.endpoint 0)⟩
  refine ⟨fun h => Std.le_trans begin.1 h,fun h => ?_⟩
  apply Std.not_lt.mp
  intro lt
  obtain ⟨i,hi,own⟩ := (B.part.union_iff c x).mpr ⟨h,Std.lt_trans lt begin.2⟩
  obtain ⟨D,j,hj,_,_,e⟩ := Block.cover hp hk B.part hi
  exact outside ⟨D,j,hj,(e x).mpr own⟩

variable [Field X] [OrderedRing X]
variable {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m}
namespace Charts
variable (A : Charts H s j) (complete : Complete X) (actual : List {t // H.cell s t})
    (res : Fin m) (E : List X)

theorem gap_bound_components (cs : List (Component (A.line complete) (A.marks complete actual)))
    (all : ∀ C, C ∈ cs) :
    ∃ g : List ((A.candidates complete actual res).layout E).Gap,
      g.Nodup ∧ g.length ≤ cs.length + 2 * E.length + 1 ∧ ∀ d, d ∈ g := by
  let T := A.line complete
  let M := A.marks complete actual
  let C := A.candidates complete actual res
  let S := C.layout E
  have hp := Nat.zero_lt_of_lt res.isLt
  let first : Component T M → Block T M complete m res.val :=
    fun D => ⟨D,Chunk.atCell hp res.isLt ⟨0,D.positive complete⟩⟩
  let test : Component T M → S.Test := fun D => (.inl (first D),false)
  let ts := cs.map test ++ S.endpointTests
  have side (B : Block T M complete m res.val) {x : X} (hx : S.Free x) :
      S.left B ≤ x ↔ B.part.a ≤ x :=
    B.outside_side hp res.isLt ((C.free_iff E).mp hx)
  have sep (x y : X) (hx : S.Free x) (hy : S.Free y)
      (same : ∀ t ∈ ts, S.code x t ↔ S.code y t) : S.code x = S.code y := by
    funext t
    apply propext
    rcases t with ⟨B|e,r⟩
    · have u : S.left (first B.part) ≤ x ↔ S.left (first B.part) ≤ y :=
        same (test B.part) (List.mem_append_left _ (List.mem_map.mpr ⟨_,all B.part,rfl⟩))
      have v : B.part.a ≤ x ↔ B.part.a ≤ y :=
        (side (first B.part) hx).symm.trans (u.trans (side (first B.part) hy))
      have left := (side B hx).trans (v.trans (side B hy).symm)
      cases r
      · exact left
      · have pos := C.positive_extent E B
        exact (S.side hx B pos).trans (left.trans (S.side hy B pos).symm)
    · exact same _ (List.mem_append_right _ (S.endpoint_mem e r))
  have eq : ts.length = cs.length + 2 * E.length := by
    unfold ts Layout.endpointTests
    rw [List.length_append,List.length_map,List.length_append,List.length_map,
      List.length_map,List.length_attach,Nat.two_mul]
    rfl
  rw [← eq]
  exact S.enumerate ts sep

theorem gap_bound :
    ∃ g : List ((A.candidates complete actual res).layout E).Gap,
      g.Nodup ∧ g.length ≤ (A.marks complete actual).length + 2 * E.length + 1 ∧
      ∀ d, d ∈ g := by
  obtain ⟨cs,_,lim,all⟩ := Component.finite (A.line complete) (A.marks complete actual)
  obtain ⟨g,nd,n,h⟩ := A.gap_bound_components complete actual res E cs all
  exact ⟨g,nd,Nat.le_trans n (Nat.add_le_add_right (Nat.add_le_add_right lim _) _),h⟩

end Charts
end MISR.Walk.Marked
