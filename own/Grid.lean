module
public import RoundAudit

/-!
# Physical ownership on a moving component

The coordinates are in the physical order fixed before any version cuts.
On a line, `¬ x < a ∧ x < b` is the half-open interval [a,b). The arguments
only use strict transitivity and order reflection of the return map. We use the
increasing extension moving to the right, which may be the inverse of the
return. Only a finite initial segment of the orbit is used for any one block.
-/
@[expose] public section
namespace MISR.Walk.Opened

structure Grid (X : Type) [LT X] where
  f : X → X
  z : Nat → X
  trans : ∀ {a b c : X}, a < b → b < c → a < c
  irr : ∀ x : X, ¬ x < x
  mono : ∀ a b, f a < f b ↔ a < b
  step : ∀ i, f (z i) = z (i+1)
  rise : ∀ i, z i < z (i+1)

namespace Grid
variable {X : Type} [LT X]

/-- The only positive displacement needed is at the initial mark. -/
def fromMark (f : X → X) (a : X)
    (tr : ∀ {x y z : X}, x < y → y < z → x < z)
    (ir : ∀ x : X, ¬ x < x) (order : ∀ x y, f x < f y ↔ x < y)
    (ha : a < f a) : Grid X where
  f := f
  z := Nat.rec a (fun _ y => f y)
  trans := tr
  irr := ir
  mono := order
  step := fun _ => rfl
  rise := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => exact (order _ _).mpr ih

variable (G : Grid X)

def Own (i : Nat) (x : X) : Prop := ¬ x < G.z i ∧ x < G.z (i+1)

def orbit (x : X) : Nat → X
  | 0 => x
  | j+1 => G.f (orbit x j)

theorem endpoint (i : Nat) : G.Own i (G.z i) :=
  ⟨G.irr _, G.rise i⟩

theorem orbit_endpoint (j : Nat) : G.orbit (G.z 0) j = G.z j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [orbit, ih, G.step]

theorem own_step (i : Nat) (x : X) :
    G.Own (i+1) (G.f x) ↔ G.Own i x := by
  unfold Own
  rw [← G.step (i+1), ← G.step i]
  simp only [G.mono]

theorem orbit_own {x : X} (hx : G.Own 0 x) (j : Nat) :
    G.Own j (G.orbit x j) := by
  induction j with
  | zero => exact hx
  | succ j ih => exact (G.own_step j _).mpr ih

theorem below_later_mark {x : X} {i j : Nat} (hx : G.Own i x) (hij : i < j) :
    x < G.z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst i
      exact hx.2
    · exact G.trans (ih (by omega)) (G.rise j)

theorem owner_unique {i j : Nat} {x : X} (a : G.Own i x) (b : G.Own j x) :
    i = j := by
  have h₁ : ¬ i < j := fun h => b.1 (G.below_later_mark a h)
  have h₂ : ¬ j < i := fun h => a.1 (G.below_later_mark b h)
  omega

/-- A retained point belongs to its old cell intersected with the actual
transfer set. The set may itself be a singleton or have either endpoint type. -/
def clipped (V : X → Prop) (i : Nat) (x : X) : Prop :=
  G.Own i x ∧ V x

theorem clip_iff (V : X → Prop) {x : X} (hx : G.Own 0 x) (i j : Nat) :
    G.clipped V i (G.orbit x j) ↔ i = j ∧ V (G.orbit x j) := by
  constructor
  · exact fun ⟨ho,hv⟩ => ⟨G.owner_unique ho (G.orbit_own hx j),hv⟩
  · rintro ⟨rfl,hv⟩
    exact ⟨G.orbit_own hx _,hv⟩

theorem endpoint_clip (V : X → Prop) (i j : Nat) :
    G.clipped V i (G.orbit (G.z 0) j) ↔ i = j ∧ V (G.z j) := by
  rw [G.clip_iff V (G.endpoint 0), G.orbit_endpoint]

/-- With a decreasing display the formerly included left endpoint is now
the included right endpoint. The transfer predicate is in display coordinates. -/
theorem reversed_clip {Y : Type} [LT Y] (g : X → Y)
    (order : ∀ a b, g b < g a ↔ a < b) (V : Y → Prop)
    {x : X} (hx : G.Own 0 x) (i j : Nat) :
    (g (G.z (i+1)) < g (G.orbit x j) ∧ ¬ g (G.z i) < g (G.orbit x j) ∧
      V (g (G.orbit x j))) ↔ i = j ∧ V (g (G.orbit x j)) := by
  rw [order, order]
  exact (show _ ↔ G.clipped (fun a => V (g a)) i (G.orbit x j) from
    ⟨fun ⟨a,b,c⟩ => ⟨⟨b,a⟩,c⟩, fun ⟨⟨b,a⟩,c⟩ => ⟨a,b,c⟩⟩).trans
      (G.clip_iff _ hx i j)


/-- Integer coordinates are a concrete endpoint specialization. -/
def unitTranslation : Grid Int where
  f x := x + 1
  z i := (i : Int)
  trans := fun h h' => Int.lt_trans h h'
  irr := Int.lt_irrefl
  mono := by intros; omega
  step := by intro i; omega
  rise := by intro i; omega

/-- On the orbit 2 → 3 → 4 the point 3 is retained as a singleton.
Its owner is cell 3. With direction reversed, it belongs to (−4,−3]. -/
theorem landing_at_three :
    let G := unitTranslation
    let x := G.orbit (G.z 0) 3
    G.f (G.z 2) = x ∧ G.f x = G.z 4 ∧
    (∀ i, G.clipped (fun t => t = 3) i x ↔ i = 3) ∧
    (∀ i, (- G.z (i+1) < -x ∧ ¬ - G.z i < -x ∧ -x = -3) ↔ i = 3) ∧
    ¬ G.clipped (fun t => t < 3) 3 x := by
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro i
    rw [unitTranslation.endpoint_clip]
    exact ⟨And.left, fun hi => ⟨hi, rfl⟩⟩
  · intro i
    have ord : ∀ a b : Int, -b < -a ↔ a < b := by intros; omega
    have h := unitTranslation.reversed_clip (fun t : Int => -t) ord
      (fun t => t = -3) (unitTranslation.endpoint 0) i 3
    exact h.trans ⟨And.left, fun hi => ⟨hi, rfl⟩⟩
  · rw [unitTranslation.endpoint_clip]
    exact fun h => Int.lt_irrefl 3 h.2

/-- Resetting to left-closed cells in the reversed display incorrectly
puts the same point in cell 2, even though its physical owner is 3. -/
theorem reset_disagrees :
    let G := unitTranslation
    let x := G.orbit (G.z 0) 3
    G.Own 3 x ∧ ¬ G.Own 2 x ∧ (-G.z 3 ≤ -x ∧ -x < -G.z 2) := by
  dsimp only [Own]
  decide

end Grid
end MISR.Walk.Opened
