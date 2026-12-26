module
public import EndInstall

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

namespace EndTest

/-- Two zero-link end traces. The domain/image match at opposite
closed endpoints, so a source cut cannot be copied to the second leg. -/
def V (x : Int) := 0 ≤ x ∧ x ≤ 2

def shift : ReturnMap Int where
  dom _ := True
  rho x := x+2
  convex := fun _ _ _ _ _ _ _ => trivial
  orient := .inl (by intros; simp only at *; omega)
  inj := by intros; omega
  image := by
    intro x y z _ _ _ _
    exact ⟨y-2,trivial,by omega⟩

theorem only_zero (x : Int) : shift.cut V x ↔ x = 0 := by
  change (True ∧ (0 ≤ x ∧ x ≤ 2) ∧ (0 ≤ x+2 ∧ x+2 ≤ 2)) ↔ x = 0
  constructor
  · intro h; omega
  · rintro rfl; decide +kernel

def pin (p : Bool) (x : Int) : Copy Bool Int := ((p,x),false)

def next (z : Copy Bool Int) :=
  if z = pin false 0 then some (pin true 2) else
  if z = pin true 2 then some (pin false 0) else none

def stub (p : Bool) : Strip Int Bool Int where
  dom := V
  convex := by intro x y z h g l r; unfold V at *; omega
  d := 0
  panel _ := p
  level _ := id
  port _ := false
  oriented _ _ := .inl (fun _ _ _ _ h => h)
  inject _ _ _ _ _ _ e := e
  image := by
    intro _ _ x y z hx hz l r
    simp only [id_eq,exists_eq_right,V] at *
    omega
  cyclic := false

def pair : Layer Int Bool Int 2 next where
  rows i := stub (EndFiber.side i)
  separate := by
    intro i j k l x y a b _ _ h e
    have q : EndFiber.side i = EndFiber.side k := congrArg Prod.fst e
    have g := congrArg EndFiber.slot q
    rw [EndFiber.slot_side,EndFiber.slot_side] at g
    change j ≤ 0 at a
    change l ≤ 0 at b
    exact h.elim (fun ne => ne g) (fun ne => ne (by omega))
  links := by intro _ _ _ _ h; exact False.elim (Nat.not_lt_zero _ h)
  cyclicWords _ _ := False

def plan : EndPair pair V shift where
  cv := (stub false).convex
  idx := EndFiber.slot
  inj _ _ e := by simpa only [EndFiber.side_slot] using congrArg EndFiber.side e
  onto i := ⟨_,EndFiber.slot_side i⟩
  dom _ := rfl
  cross := by
    intro x h
    obtain rfl := (only_zero x).mp h
    exact ⟨rfl,rfl⟩

theorem singleton_splice (r : Bool) (x : Int) (hx : V x) :
    (∃ d t, plan.layer.rowAt 0 d t (r,x)) ↔ x = (if r then 2 else 0) := by
  have e : pair.rowAt (plan.idx r) 0 x (r,x) := by
    cases r <;> exact ⟨Nat.le_refl _,hx,rfl⟩
  exact plan.singleton_owner 0 only_zero r e

theorem joined_edge (z w : Copy Bool Int) :
    plan.layer.Primitive z w ↔ Unordered z w (pin false 0) (pin true 2) := by
  rw [plan.exact_edges]
  constructor
  · rintro (⟨i,x,h,j,l,_⟩|⟨x,h,g⟩)
    · exact False.elim (Nat.not_lt_zero j l)
    · obtain rfl := (only_zero x).mp h
      exact g
  · intro h
    exact .inr ⟨0,(only_zero 0).mpr rfl,h⟩

theorem wrong_cut_fails :
    (∃ d t, plan.layer.rowAt 0 d t (true,2)) ∧
    ¬ (∃ d t, plan.layer.rowAt 0 d t (true,0)) ∧
    (∃ d t, plan.layer.rowAt 0 d t (false,0)) := by
  rw [singleton_splice true 2 (by unfold V; decide), singleton_splice true 0 (by unfold V; decide),
    singleton_splice false 0 (by unfold V; decide)]
  decide +kernel

def reverseMap : ReturnMap Int where
  dom _ := True
  rho x := 2-x
  convex := fun _ _ _ _ _ _ _ => trivial
  orient := .inr (by intro x y _ _ l; change 2-y ≤ 2-x; omega)
  inj := by intros; omega
  image := by
    intro x y z _ _ _ _
    exact ⟨2-y,trivial,by omega⟩

theorem reverse_singleton (x : Int) :
    reverseMap.cut (fun y => 1 ≤ y ∧ y ≤ 2) x ↔ x = 1 := by
  change (True ∧ (1 ≤ x ∧ x ≤ 2) ∧ (1 ≤ 2-x ∧ 2-x ≤ 2)) ↔ x = 1
  constructor
  · intro h; omega
  · rintro rfl; decide +kernel

theorem reverse_fixed (r : Bool) (x : Int) :
    reverseMap.atEnd (fun y => 1 ≤ y ∧ y ≤ 2) r x ↔ x = 1 := by
  rw [reverseMap.singleton_end _ 1 reverse_singleton]
  cases r <;> rfl

theorem empty_cut (x : Int) : ¬ shift.cut (fun y => 0 ≤ y ∧ y < 2) x := by
  change ¬ (True ∧ (0 ≤ x ∧ x < 2) ∧ (0 ≤ x+2 ∧ x+2 < 2))
  intro h
  omega

theorem empty_gap (x : Int) (hx : 0 ≤ x ∧ x < 2) (r b : Bool) :
    EndSplit.gap (fun y => 0 ≤ y ∧ y < 2)
      (shift.atEnd (fun y => 0 ≤ y ∧ y < 2) r) b x ↔ b = false := by
  have none (z : Int) : ¬ shift.atEnd (fun y => 0 ≤ y ∧ y < 2) r z := by
    rw [ReturnMap.atEnd_iff]
    rintro ⟨t,h,_⟩
    exact empty_cut t h
  cases b <;> simp [EndSplit.gap,EndSplit.afterSome,none,hx]

end EndTest

end MISR.Walk.Overlay.Cyclic

