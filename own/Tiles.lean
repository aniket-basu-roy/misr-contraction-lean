module
public import Dynamics
public import MarkList

/-! # One finite grid per marked component

The index records its two extreme marks and its unique rightward direction.
The list need not be sorted and may have duplicates or consist only of fixed points.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Opened

theorem trim {α : Type} (l : List α) :
    ∃ t : List α, t.Nodup ∧ t.length ≤ l.length ∧ ∀ x, x ∈ t ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨t,hn,hl,mem⟩ := ih
    by_cases e : a ∈ t
    · refine ⟨t,hn,Nat.le_succ_of_le hl,fun x => ?_⟩
      rw [List.mem_cons,← mem]
      exact ⟨Or.inr,fun k => k.elim (fun eq => eq.symm ▸ e) id⟩
    · exact ⟨a :: t,List.nodup_cons.mpr ⟨e,hn⟩,Nat.succ_le_succ hl,
        fun x => by simp only [List.mem_cons,mem]⟩

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {T : Auto X} {M : List X}

structure Component (T : Auto X) (M : List X) where
  dir : Bool
  a : X
  b : X
  first : a ∈ M
  last : b ∈ M
  connected : T.Together dir a b
  bounds : ∀ y, y ∈ M → T.Together dir a y → a ≤ y ∧ y ≤ b

namespace Component
variable (C : Component T M)

omit [Std.LawfulOrderLT X] in
theorem move : T.Moves C.dir C.a := T.together_left C.connected
omit [Std.LawfulOrderLT X] [Std.IsLinearOrder X] in
theorem ordered : C.a ≤ C.b := (C.bounds _ C.last C.connected).1

theorem exists_at {x : X} (hx : x ∈ M) (moving : ¬ T.Fixed x) :
    ∃ C : Component T M, T.Together C.dir C.a x := by
  obtain ⟨r,h⟩ := T.moves_of_not_fixed moving
  obtain ⟨a,b,ma,mb,ax,ab,bds⟩ := T.extremes M hx h
  exact ⟨⟨r,a,b,ma,mb,ab,bds⟩,ax⟩

theorem same (D : Component T M) {x : X}
    (h : T.Together C.dir C.a x) (g : T.Together D.dir D.a x) : C = D := by
  have eq := T.moves_unique (T.together_right h) (T.together_right g)
  cases C with
  | mk r a b ma mb ab bounds =>
    cases D with
    | mk q p t mp mt pt more =>
      change r = q at eq
      subst q
      have ap := T.together_trans h (T.together_symm g)
      have pa := T.together_symm ap
      have aa := Std.le_antisymm (bounds p mp ap).1 (more a ma pa).1
      have bb := Std.le_antisymm (more b mb (T.together_trans pa ab)).2
        (bounds t mt (T.together_trans ap pt)).2
      subst p; subst t; rfl

theorem by_left (D : Component T M) (e : C.a = D.a) : C = D :=
  C.same D (T.together_refl C.move) (e.symm ▸ T.together_refl D.move)

private noncomputable def lookup (T : Auto X) (M : List X) (a : X) :
    Option (Component T M) := by
  classical
  exact if h : ∃ C : Component T M, C.a = a then some (Classical.choose h) else none

theorem finite (T : Auto X) (M : List X) :
    ∃ l : List (Component T M), l.Nodup ∧ l.length ≤ M.length ∧ ∀ C, C ∈ l := by
  classical
  obtain ⟨l,nd,le,mem⟩ := trim (M.filterMap (lookup T M))
  refine ⟨l,nd,Nat.le_trans le (List.length_filterMap_le ..),fun C => (mem C).mpr ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨C.a,C.first,?_⟩
  have ex : ∃ D : Component T M, D.a = C.a := ⟨C,rfl⟩
  unfold lookup
  rw [dite_eq_left ex]
  exact congrArg some ((Classical.choose ex).by_left C (Classical.choose_spec ex))

def grid := T.grid C.dir C.a C.move
variable (c : Complete X)
noncomputable def count := T.stop C.dir C.a C.b C.move c C.connected

theorem positive : 0 < C.count c :=
  T.stop_pos C.dir C.a C.b C.move c C.connected C.ordered

theorem passed : C.b < C.grid.z (C.count c) :=
  T.past C.dir C.a C.b C.move c C.connected

theorem minimal {i : Nat} (hi : i < C.count c) : C.grid.z i ≤ C.b :=
  T.before C.dir C.a C.b C.move c C.connected hi

theorem member {i : Nat} {x : X} (hx : C.grid.Own i x) : T.Together C.dir C.a x :=
  T.together_cell C.grid (r:=C.dir) rfl i hx

theorem disjoint (D : Component T M) {i j : Nat} {x : X}
    (hx : C.grid.Own i x) (hy : D.grid.Own j x) : C = D ∧ i = j := by
  have eq := C.same D (C.member hx) (D.member hy)
  subst D
  exact ⟨rfl,C.grid.owner_unique hx hy⟩

theorem covers {x : X} (hx : x ∈ M) (h : T.Together C.dir C.a x) :
    ∃ i, i < C.count c ∧ C.grid.Own i x :=
  T.cover C.dir C.a C.b C.move c C.connected (C.bounds x hx h).1 (C.bounds x hx h).2

theorem fixed_out {x : X} (fixed : T.Fixed x) (i : Nat) : ¬ C.grid.Own i x :=
  fun h => T.not_fixed_of_moves (T.together_right (C.member h)) fixed

theorem owner {x : X} (hx : x ∈ M) (moving : ¬ T.Fixed x) :
    ∃ (C : Component T M) (i : Nat), i < C.count c ∧ C.grid.Own i x ∧
      ∀ (D : Component T M) (j : Nat), D.grid.Own j x → C = D ∧ i = j := by
  obtain ⟨C,h⟩ := exists_at hx moving
  obtain ⟨i,hi,a⟩ := C.covers c hx h
  exact ⟨C,i,hi,a,fun D _ g => C.disjoint D a g⟩

theorem consecutive {r : Bool} {x y : X} (hx : x ∈ M) (hy : y ∈ M)
    (move : T.Moves r x) (step : T.map r x = y) :
    ∃ (C : Component T M) (i : Nat), C.dir = r ∧ i+1 < C.count c ∧
      C.grid.Own i x ∧ C.grid.Own (i+1) y := by
  obtain ⟨C,i,_,a,_⟩ := owner c hx (T.not_fixed_of_moves move)
  have eq := T.moves_unique (T.together_right (C.member a)) move
  have fy : C.grid.f x = y := by
    change T.map C.dir x = y
    rw [eq,step]
  have b := (C.grid.own_step i x).mpr a
  rw [fy] at b
  obtain ⟨k,hk,own⟩ := C.covers c hy (C.member b)
  rw [C.grid.owner_unique own b] at hk
  exact ⟨C,i,eq,hk,a,b⟩

/-- The listed cells run in physical left-to-right order, regardless of
which way the pending link is traversed. -/
theorem pair {x y : X} (hx : x ∈ M) (hy : y ∈ M) (step : T.map false x = y) :
    (T.Fixed x ∧ x = y) ∨
    ∃ (C : Component T M) (i : Nat), i+1 < C.count c ∧
      ((C.dir = false ∧ C.grid.Own i x ∧ C.grid.Own (i+1) y) ∨
       (C.dir = true ∧ C.grid.Own i y ∧ C.grid.Own (i+1) x)) := by
  rcases Std.lt_trichotomy x y with fwd|e|rev
  · have m : T.Moves false x := by unfold Auto.Moves; rwa [step]
    obtain ⟨C,i,d,h,a,b⟩ := consecutive c hx hy m step
    exact Or.inr ⟨C,i,h,Or.inl ⟨d,a,b⟩⟩
  · exact Or.inl ⟨step.trans e.symm,e⟩
  · have inv : T.map true y = x := by rw [← step]; exact T.inv false x
    have m : T.Moves true y := by unfold Auto.Moves; rwa [inv]
    obtain ⟨C,i,d,h,a,b⟩ := consecutive c hy hx m inv
    exact Or.inr ⟨C,i,h,Or.inr ⟨d,a,b⟩⟩

/-- A fixed point cannot occur even as an excluded right endpoint. -/
theorem fixed_barrier {x : X} (fx : T.Fixed x) (i : Nat) :
    C.grid.z (i+1) < x ∨ x < C.grid.z i := by
  rcases Std.lt_trichotomy C.a x with h|h|h
  · exact Or.inl (T.barrier C.dir C.a x C.move fx h (i+1))
  · exact False.elim (T.not_fixed_of_moves C.move (h.symm ▸ fx))
  · exact Or.inr (T.above_fixed (r:=C.dir) C.grid.z (fun j => C.grid.step j) fx h i)

/-- The half-open cells fill exactly the initial segment up to the
first mark strictly past the rightmost input mark. -/
theorem union_iff (x : X) :
    (∃ i, i < C.count c ∧ C.grid.Own i x) ↔ C.a ≤ x ∧ x < C.grid.z (C.count c) := by
  constructor
  · rintro ⟨i,hi,own⟩
    refine ⟨?_,C.grid.below_later_mark own hi⟩
    have e : C.grid.z 0 ≤ C.grid.z i := by
      cases i with
      | zero => exact Std.le_refl _
      | succ i => exact Std.le_of_lt (C.grid.below_later_mark (C.grid.endpoint 0)
          (Nat.zero_lt_succ i))
    exact Std.le_trans e (Std.not_lt.mp own.1)
  · rintro ⟨ax,xb⟩
    obtain ⟨n,h,min⟩ := Auto.firstIndex (fun i => x < C.grid.z i) ⟨_,xb⟩
    have le := Nat.le_of_not_gt (fun gt : C.count c < n => min _ gt xb)
    cases n with
    | zero => exact False.elim (Std.not_lt_of_ge ax h)
    | succ i => exact ⟨i,le,min i (Nat.lt_succ_self i),h⟩

end Component

/-- A cell index is valid only before the stopping time. -/
structure Cell (T : Auto X) (M : List X) (c : Complete X) where
  part : Component T M
  idx : Fin (part.count c)

namespace Cell
variable {c : Complete X}

def owns (E : Cell T M c) (x : X) := E.part.grid.Own E.idx.val x

theorem unique {A B : Cell T M c} {x : X} (a : A.owns x) (b : B.owns x) : A = B := by
  cases A with
  | mk p i =>
    cases B with
    | mk q j =>
      obtain ⟨eq,ij⟩ := p.disjoint q a b
      subst q
      exact congrArg (Cell.mk p) (Fin.ext ij)

theorem finite (T : Auto X) (M : List X) (c : Complete X) :
    ∃ l : List (Cell T M c), l.Nodup ∧ ∀ E, E ∈ l := by
  obtain ⟨l,_,_,all⟩ := Component.finite T M
  obtain ⟨t,nd,_,mem⟩ := trim (l.flatMap fun p =>
    (List.finRange (p.count c)).map (Cell.mk (c:=c) p))
  refine ⟨t,nd,?_⟩
  rintro ⟨p,i⟩
  exact (mem _).mpr (List.mem_flatMap.mpr ⟨p,all p,List.mem_map.mpr
    ⟨i,List.mem_finRange i,rfl⟩⟩)

noncomputable def intervals (T : Auto X) (M : List X) (c : Complete X) :=
  Classical.choose (finite T M c)

theorem cover (T : Auto X) (M : List X) (c : Complete X) {x : X} (hx : x ∈ M) :
    (∃ E ∈ intervals T M c, E.owns x) ↔ ¬ T.Fixed x := by
  constructor
  · rintro ⟨E,_,h⟩ fixed
    exact E.part.fixed_out fixed _ h
  · intro nf
    obtain ⟨p,i,h,a,_⟩ := Component.owner c hx nf
    exact ⟨⟨p,⟨i,h⟩⟩,(Classical.choose_spec (finite T M c)).2 _,a⟩

end Cell
end MISR.Walk.Marked
