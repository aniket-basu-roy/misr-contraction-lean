module
public import PathExample
public import WinFraction

/-! # A nonempty simultaneous update with equality in the bound -/
@[expose] public section
namespace MISR.Walk.Overlay.PathExample
open Plan Priority

noncomputable def plan : Plan (Fin 5) Nat 2 layers :=
  ⟨pending,matching,fun a => batches a.1 a.2⟩

noncomputable def point (i : Fin 5) (h : i.val < 3) : plan.Point where
  atom := ⟨(i,key i),((pending i).mem_atoms _).mpr ⟨0,cell i⟩,pending i,
    (pieces i _ _).mpr ⟨rfl,h,rfl⟩⟩
  t := 0
  live := rfl

noncomputable def center := point 1 (by decide)
noncomputable def first := point 0 (by decide)
noncomputable def last := point 2 (by decide)

def policy : Policy (Fin 5) Nat 2 6 := fun k _ _ => k.val = 1

theorem applied (i : Fin 5) (h : 3 ≤ i.val) :
    plan.Link policy 1 (i,key i) ((pending i).pair.tip false 0)
      ((pending i).pair.tip true 0) :=
  ⟨false,0,rfl,fun q => (reserved i _ q 0).mpr ⟨rfl,h,rfl⟩,rfl,rfl⟩

theorem separate_interiors :
    ¬ plan.Reach policy 1 ((pending 3).pair.tip false 0) ((pending 4).pair.tip true 0) := by
  intro e
  have eq := ((applied 3 (by decide)).left.support 1).noninterference
    ((applied 4 (by decide)).right.support 1) e
  have bad : (3:Fin 5) = 4 := congrArg Prod.fst eq
  exact absurd bad (by decide)

theorem both_rivals :
    Rival policy center first.atom ∧ Rival policy center last.atom ∧ first.atom ≠ last.atom := by
  refine ⟨⟨false,first,true,1,rfl,opposite_iff.mpr (left 1)⟩,
    ⟨true,last,false,1,rfl,opposite_iff.mpr (right 1)⟩,?_⟩
  intro e
  have bad : (0:Fin 5) = 2 := congrArg (fun a : plan.Atom => a.parent.1) e
  exact absurd bad (by decide)

/-- Two simultaneous self-returns in version 1, two distinct rivals on
the surviving chain, and exactly one third of the permutations winning. -/
theorem sharp :
    ∃ atoms : List plan.Atom, atoms.Nodup ∧ (∀ a, a ∈ atoms) ∧
      0 < (orders atoms).length ∧ chance policy atoms center = (1:Rat)/3 := by
  obtain ⟨l,nd,full⟩ := plan.population (List.finRange 5) List.mem_finRange
  obtain ⟨b,c,ne⟩ := both_rivals
  obtain ⟨pos,h⟩ := sharp_of_two l nd full _ _ (no_self policy center)
    (two_rivals policy center) b c ne
  have e := fraction (k:=3) (by decide) pos h
  rw [Rat.natCast_ofNat] at e
  exact ⟨l,nd,full,pos,e⟩

end MISR.Walk.Overlay.PathExample
