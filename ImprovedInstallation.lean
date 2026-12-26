module
public import ImprovedContraction
public import InstallResult
@[expose] public section

/-! Connect the geometric round to the numerical one. The only extra count
needed here is the initial atom overlay inequality. -/
namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind
variable {X J P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    (F : Family J X m L) (c : Complete X) (res : Fin m)

private theorem flatBound {I Y : Type} (l : List I) (f : I → List Y) (b : Nat)
    (bound : ∀ i, (f i).length ≤ b) : (l.flatMap f).length ≤ b*l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := bound i
    omega

/-- Count actual decision data atoms by mapping each to its original
signature label and the particular surviving pending map. -/
theorem population_size (D : DecisionData (F.plan c res)) :
    D.atoms.length ≤ (2*m+4)*F.initial.length := by
  let B := F.plan c res
  let code : B.Atom → Label J m N × Pending X m L := fun a => (a.parent,a.piece)
  let targets (i : Label J m N) := (B.batch i).pieces.map (fun z => (i,z))
  have bounded (i : Label J m N) : (targets i).length ≤ 2*m+4 := by
    unfold targets
    rw [List.length_map]
    exact (F.treatment i).size c res
  have inj : ∀ x y : B.Atom, code x = code y → x = y := by
    rintro ⟨a,_,i,_⟩ ⟨b,_,j,_⟩ eq
    change (a,i) = (b,j) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  have nd : (D.atoms.map code).Nodup := D.nd.map code (fun i j ne e => ne (inj i j e))
  have sub : D.atoms.map code ⊆ F.initial.flatMap targets := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    refine List.mem_flatMap.mpr ⟨x.parent,(F.active_list.choose_spec.2.1 _).mpr x.active,?_⟩
    exact List.mem_map.mpr ⟨x.piece,x.mem,rfl⟩
  have b := Nat.le_trans (nd.length_le_of_subset sub) (flatBound _ targets _ bounded)
  rw [List.length_map] at b
  exact b

/-- The fringe, decision, installation and remaining-pending bounds follow
from the objects used in the installation. -/
noncomputable def counts_of_install
    (full : ∀ i, (F.pending i).FullLegs)
    (D : DecisionData (F.plan c res)) (π : List (F.plan c res).Atom)
    (W : Plan.Round.Permissions J X P m N) {M : Nat}
    {out : Nat → Layer X P X M (F.round c res full D π).next}
    (installed : (F.round c res full D π).Installed W out)
    (overlay : F.initial.length ≤ F.ids.length + 2*Plan.Round.total m L) :
    MISR.Integration.Counts m (Plan.Round.total m L) F.ids.length
      (Plan.Round.total m out) (F.round c res full D π).losses.length where
  atoms := F.initial.length
  fringe := D.atoms.length
  cells := D.keys.length
  overlay := overlay
  split := F.population_size c res D
  decisions := D.count
  rebuild := installed.2.2.1
  pending := installed.2.2.2.1

end MISR.Walk.Marked.Family
