module
public import Tiles
public import Cut
public import LineBridge

/-! # From finite marks to the candidate grids of a returning atom -/
@[expose] public section
namespace MISR.Walk.Marked
open Opened Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {T : Auto X} {M : List X} {c : Complete X} {p k : Nat}

/-- A consecutive piece of the finite component orbit. -/
structure Block (T : Auto X) (M : List X) (c : Complete X) (p k : Nat) where
  part : Component T M
  cut : Chunk (part.count c) p k

namespace Block
variable (B : Block T M c p k)

def grid : Grid X where
  f := B.part.grid.f
  z i := B.part.grid.z (B.cut.lo + i)
  trans := B.part.grid.trans
  irr := B.part.grid.irr
  mono := B.part.grid.mono
  step _ := B.part.grid.step _
  rise _ := B.part.grid.rise _

theorem own (i : Nat) (x : X) :
    B.grid.Own i x ↔ B.part.grid.Own (B.cut.lo+i) x := Iff.rfl

theorem disjoint (D : Block T M c p k) {i l : Nat} {x : X}
    (hi : i < B.cut.width) (hl : l < D.cut.width) (a : B.grid.Own i x)
    (b : D.grid.Own l x) : B = D := by
  obtain ⟨eq,j⟩ := B.part.disjoint D.part ((B.own i x).mp a) ((D.own l x).mp b)
  cases B with
  | mk s u =>
    cases D with
    | mk t v =>
      change s = t at eq
      subst t
      exact congrArg (Block.mk s) (u.unique v hi hl j)

theorem cover (hp : 0 < p) (hk : k < p) (C : Component T M)
    {i : Nat} (hi : i < C.count c) :
    ∃ (B : Block T M c p k) (j : Nat), j < B.cut.width ∧
      B.part = C ∧ B.cut.lo+j = i ∧ (∀ x, B.grid.Own j x ↔ C.grid.Own i x) := by
  obtain ⟨u,j,h,e⟩ := Chunk.cover hp hk hi
  refine ⟨⟨C,u⟩,j,h,rfl,e,fun x => ?_⟩
  change C.grid.Own (u.lo+j) x ↔ _
  rw [e]

theorem finite (T : Auto X) (M : List X) (c : Complete X) (hp : 0 < p) (hk : k < p) :
    ∃ l : List (Block T M c p k), l.Nodup ∧ ∀ B, B ∈ l := by
  obtain ⟨l,_,_,all⟩ := Component.finite T M
  obtain ⟨t,nd,_,mem⟩ := trim (l.flatMap fun C =>
    (Chunk.table (C.count c) hp hk).map (Block.mk (c:=c) C))
  refine ⟨t,nd,?_⟩
  rintro ⟨C,u⟩
  exact (mem _).mpr (List.mem_flatMap.mpr ⟨C,all C,List.mem_map.mpr
    ⟨u,Chunk.listed hp hk u,rfl⟩⟩)

theorem mark_iff (T : Auto X) (M : List X) (c : Complete X) (hp : 0 < p) (hk : k < p)
    {x : X} (hx : x ∈ M) :
    (∃ (B : Block T M c p k) (i : Nat), i < B.cut.width ∧ B.grid.Own i x) ↔
      ¬ T.Fixed x := by
  constructor
  · rintro ⟨B,i,_,a⟩ fx
    exact B.part.fixed_out fx _ ((B.own i x).mp a)
  · intro nf
    obtain ⟨C,i,hi,own,_⟩ := Component.owner c hx nf
    obtain ⟨B,j,hj,_,_,e⟩ := cover hp hk C hi
    exact ⟨B,j,hj,(e x).mpr own⟩

/-- The separation criterion in the actual finite block family. -/
theorem adjacent (hp : 0 < p) (hk : k < p) (C : Component T M)
    {i : Nat} (hi : i+1 < C.count c) {x y : X}
    (hx : C.grid.Own i x) (hy : C.grid.Own (i+1) y) :
    ∃ (A B : Block T M c p k) (a b : Nat), a < A.cut.width ∧ b < B.cut.width ∧
      A.grid.Own a x ∧ B.grid.Own b y ∧ (A ≠ B ↔ (i+1) % p = k) := by
  obtain ⟨u,a,ha,ea⟩ := Chunk.cover hp hk (Nat.lt_of_succ_lt hi)
  obtain ⟨v,b,hb,eb⟩ := Chunk.cover hp hk hi
  refine ⟨⟨C,u⟩,⟨C,v⟩,a,b,ha,hb,?_,?_,?_⟩
  · change C.grid.Own (u.lo+a) x
    rwa [ea]
  · change C.grid.Own (v.lo+b) y
    rwa [eb]
  · have e := u.adjacent v ha hb (by omega)
    rw [ea] at e
    simpa only [ne_eq,Block.mk.injEq,heq_eq_eq,true_and] using e

end Block
variable [Field X] [OrderedRing X]
variable {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m}

namespace Charts
variable (A : Charts H s j) (complete : Complete X) (actual : List {t // H.cell s t})

/-- Mark both geometric endpoints, even the ones excluded by the
original ownership convention. Every actual pair contributes two marks. -/
noncomputable def marks : List X :=
  let W := A.window complete
  [W.low false,W.high false,W.low true,W.high true] ++
    actual.flatMap (fun t => [H.coordinate j false t.val t.property,
      H.coordinate j true t.val t.property])

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem ends_marked (r : Bool) :
    (A.window complete).low r ∈ A.marks complete actual ∧
    (A.window complete).high r ∈ A.marks complete actual := by
  cases r <;> simp [marks]

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem marked {t : {t // H.cell s t}} (ht : t ∈ actual) (r : Bool) :
    H.coordinate j r t.val t.property ∈ A.marks complete actual := by
  apply List.mem_append.mpr
  exact Or.inr (List.mem_flatMap.mpr ⟨t,ht,by cases r <;> simp⟩)

theorem actual_step (t : {t // H.cell s t}) :
    (A.line complete).map false (H.coordinate j false t.val t.property) =
      H.coordinate j true t.val t.property :=
  (A.extends_on complete false ⟨_,t.property,rfl⟩).trans
    (A.conflict.rho_coordinate false t.property)

theorem actual_cells {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    ((A.line complete).Fixed x ∧ x = y) ∨
      ∃ (C : Component (A.line complete) (A.marks complete actual)) (i : Nat),
        i+1 < C.count complete ∧
        ((C.dir = false ∧ C.grid.Own i x ∧ C.grid.Own (i+1) y) ∨
         (C.dir = true ∧ C.grid.Own i y ∧ C.grid.Own (i+1) x)) :=
  Component.pair complete (A.marked complete actual ht false)
    (A.marked complete actual ht true) (A.actual_step complete t)

noncomputable def candidates (res : Fin m) :
    Candidates (Block (A.line complete) (A.marks complete actual) complete m res.val) H s j where
  conflict := A.conflict
  grid B := B.grid
  width B := B.cut.width
  positive B := B.cut.positive
  start B := !B.part.dir
  disjoint B D _ _ _ hi hj hx hy := B.disjoint D hi hj hx hy
  extends_on B u hu := by
    rw [Bool.not_not] at hu ⊢
    exact (A.extends_on complete B.part.dir hu).symm

theorem size (res : Fin m) (B) : (A.candidates complete actual res).width B ≤ m :=
  B.cut.small (Nat.zero_lt_of_lt res.isLt) res.isLt

theorem coverage (res : Fin m) {x : X} (hx : x ∈ A.marks complete actual) :
    (∃ B, (A.candidates complete actual res).carrier B x) ↔ ¬ (A.line complete).Fixed x :=
  Block.mark_iff _ _ complete (Nat.zero_lt_of_lt res.isLt) res.isLt hx

/-- Feed the constructed grids directly into the existing interior selector. -/
noncomputable def opened (res : Fin m) {F : Classifier (Copy P X)}
    (flags : (A.candidates complete actual res).Flags F) :=
  ((A.candidates complete actual res).selected flags).blocks

theorem evidence (res : Fin m) {F : Classifier (Copy P X)}
    (flags : (A.candidates complete actual res).Flags F) :
    let B := A.opened complete actual res flags
    ∀ k, k < m → ∀ v, B.atlas.system.offers k v → 2 ≤ hits F v →
      Nonempty (PhaseEvidence m (oldOffers L) B.atlas.system.offers (matchOf mate) F v) :=
  (A.opened complete actual res flags).evidence

end Charts
end MISR.Walk.Marked
