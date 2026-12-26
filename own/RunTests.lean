module
public import Scan

/-! # A two-sided moving example, with one fixed mark between the two orbits

One old row has two ports at every level from -4 to 4. The pending
pair with parameter t links level t to level 2t for -2 ≤ t ≤ 2.
We use a complete ordered field, not a rounded numerical orbit.
-/
@[expose] public section
namespace MISR.Walk.Marked.Double
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
  [Field X] [OrderedRing X]

def row : Strip X Unit X where
  dom x := -4 ≤ x ∧ x ≤ 4
  convex := by intro x y z hx hz xy yz; exact ⟨Std.le_trans hx.1 xy,Std.le_trans yz hz.2⟩
  d := 0
  panel _ := ()
  level _ x := x
  port _ := false
  oriented _ _ := Or.inl (by intro x y _ _ h; exact h)
  inject := by intro _ _ _ _ _ _ e; exact e
  image := by
    rintro _ _ _ y _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ l h
    exact ⟨y,⟨Std.le_trans hx.1 l,Std.le_trans h hz.2⟩,rfl⟩
  cyclic := false

def layers (_ : Nat) : Layer X Unit X 1 (fun _ => none) where
  rows _ := row
  separate := by
    intro a i b k u v hi hk _ _ d _
    change i ≤ 0 at hi
    change k ≤ 0 at hk
    exact d.elim (fun e => e (Subsingleton.elim a b)) (by omega)
  links := by intro _ _ _ _ h; exact False.elim (Nat.not_lt_zero _ h)
  cyclicWords _ _ := False

def level (r : Bool) (x : X) := if r then 2*x else x

def data : Pending X 2 (layers (X:=X)) where
  pair := {
    dom := fun x => -2 ≤ x ∧ x ≤ 2
    convex := by intro x y z hx hz xy yz; exact ⟨Std.le_trans hx.1 xy,Std.le_trans yz hz.2⟩
    panel := fun _ => ()
    port := id
    level := level
    order := by
      intro r
      left
      intro x y _ _ h
      cases r <;> simp [level] <;> grind
    inject := by
      intro r x y _ _ e
      cases r <;> simp [level] at e <;> grind }
  free := by intros; rfl
  covered := by
    intro x hx r _ _
    change -2 ≤ x ∧ x ≤ 2 at hx
    refine ⟨0,0,level r x,Nat.le_refl 0,?_,rfl⟩
    change -4 ≤ level r x ∧ level r x ≤ 4
    cases r <;> simp [level] <;> grind
  path := by intro _ _ _ _ _ _ _ _ _; rfl

def key : Signature 2 1 := fun _ r => (0,r)

theorem cell (x : X) (hx : -2 ≤ x ∧ x ≤ 2) :
    data.cell key x := by
  refine ⟨hx,fun _ r => ⟨rfl,level r x,?_,?_⟩⟩
  · change -4 ≤ level r x ∧ level r x ≤ 4
    cases r <;> simp [level] <;> grind
  · cases r <;> rfl

theorem full : (data (X:=X)).FullLegs := by
  rintro r _ y _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ a b
  change -2 ≤ x ∧ x ≤ 2 at hx
  change -2 ≤ z ∧ z ≤ 2 at hz
  change level r x ≤ y at a
  change y ≤ level r z at b
  cases r
  · exact ⟨y,⟨Std.le_trans hx.1 a,Std.le_trans b hz.2⟩,rfl⟩
  · let t := (2:X)⁻¹*y
    have e : 2*t = y := by
      unfold t
      rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
    refine ⟨t,?_,e⟩
    change -2 ≤ t ∧ t ≤ 2
    simp [level] at a b
    grind

def charts : Charts (data (X:=X)) key 0 where
  conflict := by
    have p := cell (0:X) (by grind)
    refine ⟨0,0,false,false,true,0,0,rfl,?_,p,p,rfl,?_⟩
    · change -(4:X) ≤ 0 ∧ (0:X) ≤ 4
      grind
    · change (((),(0:X)),true) = (((),2*(0:X)),true)
      rw [Semiring.mul_zero]
  full := full
  bounded := ⟨-4,4,fun _ h => h⟩
  signs := ⟨fun _ r => r,by intros; rfl⟩
  path := by intro _ h; exact False.elim (Nat.not_lt_zero _ h)
  pending := by
    intro x y _ _
    change y ≤ x ↔ 2*y ≤ 2*x
    grind
  legs := by
    intro r
    cases r
    · exact (PLOn.translate data.pair.convex 0).congr (fun x _ => Semiring.add_zero x)
    · exact (PLOn.affine data.pair.convex 2 0 (by grind)).congr (fun x _ => Semiring.add_zero _)
  rows := by
    intro r
    exact (PLOn.translate row.convex 0).congr (fun x _ => Semiring.add_zero x)

variable (c : Complete X)

private theorem point {x : X} (hx : -2 ≤ x ∧ x ≤ 2) (r : Bool) :
    data.coordinate 0 r x (cell x hx) = level r x :=
  (data.coordinate_spec 0 r x (cell x hx)).2

noncomputable def T := charts.line c

theorem forward {x : X} (hx : -2 ≤ x ∧ x ≤ 2) : (T c).map false x = 2*x := by
  let t : {x // data.cell key x} := ⟨x,cell x hx⟩
  have e := charts.actual_step c t
  change (T c).map false (data.coordinate 0 false x (cell x hx)) =
    data.coordinate 0 true x (cell x hx) at e
  rw [point hx,point hx] at e
  exact e

theorem backward {x : X} (hx : -4 ≤ x ∧ x ≤ 4) : 2*((T c).map true x) = x := by
  let t := (2:X)⁻¹*x
  have e : 2*t = x := by
    unfold t
    rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have eq : (T c).map false t = x := (forward c (x:=t) (by grind)).trans e
  have inv := (T c).inv false t
  rw [eq] at inv
  change (T c).map true x = t at inv
  rw [inv,e]

theorem fixed : (T c).Fixed 0 := by
  show (T c).map false 0 = 0
  rw [forward c (by grind),Semiring.mul_zero]

theorem rightward : (T c).Together false 1 4 := by
  intro x h
  change x < (T c).map false x
  by_cases e : x ≤ 2
  · rw [forward c (by grind)]
    grind
  · have z := ((T c).mono false 2 x).mpr (Std.not_le.mp e)
    rw [forward c (by grind)] at z
    grind

theorem leftward : (T c).Together true (-4) (-1) := by
  intro x h
  have z := backward c (x:=x) (by grind)
  change x < (T c).map true x
  grind

def marks : List X := [-4,-2,-1,0,1,2,4]

noncomputable def pos : Component (T c) marks where
  dir := false
  a := 1
  b := 4
  first := by simp [marks]
  last := by simp [marks]
  connected := rightward c
  bounds := by
    intro y h k
    have m := (T c).not_fixed_of_moves (a:=0) (r:=false)
    have f := fixed c
    have n : ¬ y ≤ 0 := fun l => m (k 0 (Or.inr ⟨l,by grind⟩)) f
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at h
    grind

noncomputable def neg : Component (T c) marks where
  dir := true
  a := -4
  b := -1
  first := by simp [marks]
  last := by simp [marks]
  connected := leftward c
  bounds := by
    intro y h k
    have n : ¬ 0 ≤ y := fun l => (T c).not_fixed_of_moves
      (k 0 (Or.inl ⟨by grind,l⟩)) (fixed c)
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at h
    grind

theorem landing_pos : (pos c).grid.z 2 = 4 := by
  have a := forward c (x:=1) (by grind)
  have b := forward c (x:=2) (by grind)
  change (T c).map false ((T c).map false 1) = 4
  rw [a,Semiring.mul_one,b]
  grind

theorem landing_neg : (neg c).grid.z 2 = -1 := by
  have a := backward c (x:=-4) (by grind)
  have b := backward c (x:=-2) (by grind)
  have j : (T c).map true (-4) = -2 := by grind
  change (T c).map true ((T c).map true (-4)) = -1
  rw [j]
  grind

theorem three_each : (pos c).count c = 3 ∧ (neg c).count c = 3 :=
  ⟨(T c).landing false 1 4 (pos c).move c (pos c).connected
     (pos c).ordered (i:=2) (landing_pos c),
   (T c).landing true (-4) (-1) (neg c).move c (neg c).connected
     (neg c).ordered (i:=2) (landing_neg c)⟩

theorem fixed_excluded : ¬ ∃ E ∈ Cell.intervals (T c) marks c, E.owns 0 := by
  intro h
  exact ((Cell.cover (T c) marks c (x:=0) (by simp [marks])).mp h) (fixed c)

theorem reversed_last :
    (neg c).grid.Own 2 (-1) ∧ ¬ (neg c).grid.Own 1 (-1) ∧
    -1 < (neg c).grid.z 3 ∧ (neg c).grid.z 3 < 0 := by
  have e := (neg c).grid.endpoint 2
  rw [landing_neg c] at e
  have p := (neg c).passed c
  rw [(three_each c).2] at p
  exact ⟨e,fun h => (by have bad := (neg c).grid.owner_unique e h; omega),
    p,(T c).barrier true (-4) 0 (neg c).move (fixed c) (by grind) 3⟩

theorem widths :
    (Chunk.table 3 (m:=2) (k:=0) (by decide) (by decide)).map Chunk.width = [2,1] ∧
    (Chunk.table 3 (m:=2) (k:=1) (by decide) (by decide)).map Chunk.width = [1,2] :=
  by decide +kernel

end MISR.Walk.Marked.Double
