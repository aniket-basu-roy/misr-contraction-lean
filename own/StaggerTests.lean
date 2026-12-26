module
public import StaggerSeed

/-! # Boundary and small-period regression checks

The integer orbit checks in this module use the old six-version test
atlas. The general installed-layer theorems are in StaggerPhysical,
StaggerWitness, StaggerGap and StaggerResult.
-/
@[expose] public section
namespace MISR.Walk.Opened.Test

theorem midpoint (r : Bool) :
    (two r).point 1 = (strip.grid ()).z 3 := by cases r <;> rfl

theorem tight_pair (r : Bool) :
    (∀ i, (strip.grid ()).Own i ((two r).point 1) ↔ i = 3) ∧
    ¬ strip.offers 0 (two r).path ∧ ¬ strip.offers 1 (two r).path ∧
    strip.offers 2 (two r).path := by
  have n : (two r).n = 2 := rfl
  have ep := midpoint r
  have rule := (two r).boundary_offers n (j:=3) ep
  refine ⟨((two r).boundary_pair n (j:=3) ep).2.1,?_,?_,?_⟩
  · intro h
    exact ((rule 0 (by change 0 < 3; decide)).mp h).1 rfl
  · intro h
    exact ((rule 1 (by change 1 < 3; decide)).mp h).2.2 (by change 4 % 3 = 1; decide +kernel)
  · exact (rule 2 (by change 2 < 3; decide)).mpr (by
      change 2 ≠ 0 ∧ 3 % 3 ≠ 2 ∧ 4 % 3 ≠ 2
      decide +kernel)

def early (r : Bool) : Run strip :=
  { two r with lo := 0, hi := 2, order := by decide, stop := by change 2 < 6; decide }

theorem both_active_cut (r : Bool) (i : Nat) : ¬ strip.offers i (early r).path := by
  intro off
  have p := ((early r).offers_full (by change 2 ≤ 2; decide) i).mp off
  obtain ⟨k,hk,eq,active,z⟩ := p
  change k < 3 at hk
  change k ≠ 0 at active
  change zone 3 k 0 = zone 3 k 2 at z
  have a : 1 ≠ k := no_internal_cut z 1 (by decide) (by decide)
  have b : 2 ≠ k := no_internal_cut z 2 (by decide) (by decide)
  omega

theorem small_period {X C K : Type} [LT X] {m : Nat} {A : Offers C}
    {M : Matching C} {F : Classifier C} {S : System X C K m A M F}
    (Q : Run S) (p : (S.family Q.b).size ≤ 2) (multi : 2 ≤ Q.n) (i : Nat) :
    ¬ S.offers i Q.path := by
  intro h
  have bound := (Q.phase_width ((Q.offers_full multi i).mp h)).1
  omega

end MISR.Walk.Opened.Test
