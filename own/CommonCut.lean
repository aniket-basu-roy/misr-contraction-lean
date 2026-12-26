module
public import Scan

/-! # Common cuts in the full list of elementary intervals

Charge a pair by its physical boundary index, before testing a block for
selection. For listed pairs, this criterion agrees with separation by the
actual chunks. The residue is unique even in a reversed component.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {T : Auto X} {M : List X} {c : Complete X} {p k : Nat} {x y : X}

/-- The boundary between cells i and i+1 is internal to this component.
Its left-to-right index is i+1, in either direction of traversal. -/
def Charged (T : Auto X) (M : List X) (c : Complete X) (p k : Nat) (x y : X) : Prop :=
  ∃ (C : Component T M) (i : Nat), i+1 < C.count c ∧ (i+1)%p = k ∧
    ((C.grid.Own i x ∧ C.grid.Own (i+1) y) ∨ (C.grid.Own i y ∧ C.grid.Own (i+1) x))

namespace Charged

theorem ne (h : Charged T M c p k x y) : x ≠ y := by
  rintro rfl
  obtain ⟨C,i,_,_,a⟩ := h
  obtain ⟨hx,hy⟩ := a.elim id id
  exact Nat.ne_of_lt (Nat.lt_succ_self i) (C.grid.owner_unique hx hy)

/-- A physical pair cannot meet boundaries with different common residues. -/
theorem unique {l : Nat} (h : Charged T M c p k x y) (g : Charged T M c p l x y) :
    k = l := by
  obtain ⟨C,i,_,r,a⟩ := h
  obtain ⟨D,j,_,s,b⟩ := g
  have e : i = j := by
    rcases a with ⟨u,v⟩|⟨u,v⟩ <;> rcases b with ⟨m,n⟩|⟨m,n⟩
    · exact (C.disjoint D u m).2
    · have p₁ := (C.disjoint D u n).2
      have p₂ := (C.disjoint D v m).2
      omega
    · have p₁ := (C.disjoint D u n).2
      have p₂ := (C.disjoint D v m).2
      omega
    · exact (C.disjoint D u m).2
  rw [← r,← s,e]

/-- The forward implication does not require that the points are actual. -/
theorem separated (h : Charged T M c p k x y) (hk : k < p) :
    ∃ (B D : Block T M c p k),
      (∃ i, i < B.cut.width ∧ B.grid.Own i x) ∧
      (∃ j, j < D.cut.width ∧ D.grid.Own j y) ∧ B ≠ D := by
  obtain ⟨C,i,hi,r,a⟩ := h
  rcases a with ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨B,D,l,q,hl,hq,b,d,e⟩ := Block.adjacent (Nat.zero_lt_of_lt hk) hk C hi u v
    exact ⟨B,D,⟨l,hl,b⟩,⟨q,hq,d⟩,e.mpr r⟩
  · obtain ⟨B,D,l,q,hl,hq,b,d,e⟩ := Block.adjacent (Nat.zero_lt_of_lt hk) hk C hi u v
    exact ⟨D,B,⟨q,hq,d⟩,⟨l,hl,b⟩,Ne.symm (e.mpr r)⟩

/-- Conversely, for a marked return pair there is no other way to separate
its coordinates into distinct moving blocks. -/
theorem of_separated (hk : k < p) (hx : x ∈ M) (hy : y ∈ M) (step : T.map false x = y)
    {B D : Block T M c p k} {l q : Nat} (hl : l < B.cut.width) (hq : q < D.cut.width)
    (bx : B.grid.Own l x) (dy : D.grid.Own q y) (ne : B ≠ D) :
    Charged T M c p k x y := by
  rcases Component.pair c hx hy step with ⟨_,eq⟩ | ⟨C,i,hi,a⟩
  · rw [← eq] at dy
    exact False.elim (ne (B.disjoint D hl hq bx dy))
  rcases a with ⟨_,u,v⟩|⟨_,u,v⟩
  · obtain ⟨F,G,j,n,hj,hn,f,g,e⟩ := Block.adjacent (Nat.zero_lt_of_lt hk) hk C hi u v
    have bl := B.disjoint F hl hj bx f
    have dr := D.disjoint G hq hn dy g
    exact ⟨C,i,hi,e.mp (fun s => ne (bl.trans (s.trans dr.symm))),Or.inl ⟨u,v⟩⟩
  · obtain ⟨F,G,j,n,hj,hn,f,g,e⟩ := Block.adjacent (Nat.zero_lt_of_lt hk) hk C hi u v
    have br := B.disjoint G hl hn bx g
    have dl := D.disjoint F hq hj dy f
    exact ⟨C,i,hi,e.mp (fun s => ne (br.trans (s.symm.trans dl.symm))),Or.inr ⟨u,v⟩⟩

end Charged

variable [Field X] [OrderedRing X]
variable {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m}

namespace Charts
variable (A : Charts H s j) (complete : Complete X) (actual : List {t // H.cell s t})

theorem cut_iff (res : Fin m) {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    Charged (A.line complete) (A.marks complete actual) complete m res.val x y ↔
      ∃ b d, (A.candidates complete actual res).carrier b x ∧
        (A.candidates complete actual res).carrier d y ∧ b ≠ d := by
  constructor
  · exact fun h => h.separated res.isLt
  · rintro ⟨b,d,⟨l,hl,bx⟩,⟨q,hq,dy⟩,ne⟩
    exact Charged.of_separated res.isLt (A.marked complete actual ht false)
      (A.marked complete actual ht true) (A.actual_step complete t)
      (B:=b) (D:=d) hl hq bx dy ne

/-- No fixed pair is charged. Every moving actual pair has exactly one
charge residue in Fin m. No separate positivity premise is needed. -/
theorem charge_count {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    let hit := fun r : Fin m =>
      Charged (A.line complete) (A.marks complete actual) complete m r.val x y
    (x = y ∧ ∀ r, ¬ hit r) ∨
      (x ≠ y ∧ ∃ r, hit r ∧ ∀ s, hit s → s = r) := by
  intro x y hit
  rcases A.actual_cells complete actual ht with ⟨_,e⟩|⟨C,i,hi,a⟩
  · exact Or.inl ⟨e,fun _ h => Charged.ne h e⟩
  · let r : Fin m := ⟨(i+1)%m,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have h : hit r := by
      refine ⟨C,i,hi,rfl,?_⟩
      exact a.imp And.right And.right
    exact Or.inr ⟨Charged.ne h,r,h,fun _ g => Fin.ext (Charged.unique g h)⟩

end Charts
end MISR.Walk.Marked
