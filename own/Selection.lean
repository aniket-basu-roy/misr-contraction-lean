module
public import Interior

/-!
# Whole-block selection for a single returning atom

Start with a family of disjoint candidate grids on the witness coordinate.
A grid may extend past either end of the atom. Keep exactly those blocks
whose entire half-open carrier is in the intersection. The return law on
the original range is the only required property of the extension.
-/
@[expose] public section
namespace MISR.Walk.Overlay
open Opened

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
    {H : Pending D m L} {s : Signature m N} {j : Fin m}
variable {K : Type} [LT U] {F : Classifier (Copy P Y)}

structure Candidates (K : Type) (H : Pending D m L) (s : Signature m N)
    (j : Fin m) where
  conflict : H.InternalAt s j
  grid : K → Grid U
  width : K → Nat
  positive : ∀ b, 0 < width b
  start : K → Bool
  disjoint : ∀ b c i k u, i < width b → k < width c →
    (grid b).Own i u → (grid c).Own k u → b = c
  extends_on : ∀ b u, H.imageAt s j (!(start b)) u →
    conflict.rho (!(start b)) u = (grid b).f u

namespace Candidates
variable (C : Candidates K H s j)

def carrier (b : K) (u : U) : Prop :=
  ∃ i, i < C.width b ∧ (C.grid b).Own i u

def keep (b : K) : Prop := ∀ u, C.carrier b u → H.overlap s j u

def interior (u : U) : Prop := ∃ b, C.keep b ∧ C.carrier b u

theorem interior_subset {u : U} (hu : C.interior u) : H.overlap s j u := by
  obtain ⟨_,h,a⟩ := hu
  exact h _ a

theorem keep_iff (b : K) : C.keep b ↔
    ∀ r u, C.carrier b u → H.imageAt s j r u :=
  ⟨fun h r u a => Pending.at_leg (h u a) r,fun h u a => ⟨h false u a,h true u a⟩⟩

/-- Meeting a closed hull is insufficient. All owned points must belong. -/
theorem excluded {b : K} {u : U} (a : C.carrier b u) (out : ¬ H.overlap s j u) :
    ¬ C.keep b := fun h => out (h u a)

theorem singleton_width {u : U} (one : ∀ v, H.overlap s j v → v = u)
    {b : K} (h : C.keep b) : C.width b = 1 := by
  have pos := C.positive b
  have e₀ := one _ (h _ ⟨0,pos,(C.grid b).endpoint 0⟩)
  by_cases two : 1 < C.width b
  · have e₁ := one _ (h _ ⟨1,two,(C.grid b).endpoint 1⟩)
    have a := (C.grid b).rise 0
    rw [e₀,show (C.grid b).z (0+1) = u from e₁] at a
    exact False.elim ((C.grid b).irr _ a)
  · omega

/-- Physical flag hypotheses only concern internal returns of kept blocks.
No discarded pending pair is required to be flagged. -/
structure Flags (C : Candidates K H s j) (F : Classifier (Copy P Y)) : Prop where
  distinct : ∀ r t y z, H.pair.dom y → H.pair.dom z →
    H.pair.tip r y = H.pair.tip t z → r = t
  old : ∀ a c, mate a = some c → F (a,c) = false
  new : ∀ b, C.keep b → ∀ i u, i+1 < C.width b → (C.grid b).Own i u →
    ∀ y (hy : H.cell s y), H.coordinate j (!(C.start b)) y hy = u →
    F (H.pair.tip false y,H.pair.tip true y) = true ∧
    F (H.pair.tip true y,H.pair.tip false y) = true

def selected (flags : C.Flags F) : Interior U {b // C.keep b} D Unit m L F where
  pending _ := H
  matching _ _ r t y z a b e := ⟨Subsingleton.elim _ _,flags.distinct r t y z a b e⟩
  grid b := C.grid b.val
  width b := C.width b.val
  positive b := C.positive b.val
  arc _ := ()
  key _ := s
  witness _ := j
  common _ _ _ _ := rfl
  conflict _ := C.conflict
  start b := C.start b.val
  param _ := id
  whole b i u hi hu := b.property u ⟨i,hi,hu⟩
  disjoint := by
    intro b c x y i k hi hk hx hy _ _ e
    change x = y at e
    subst y
    exact ⟨Subtype.ext (C.disjoint _ _ _ _ _ hi hk hx hy),rfl⟩
  orbit b i u hi hu := C.extends_on b.val u
    (Pending.at_leg (b.property u ⟨i,Nat.lt_of_succ_lt hi,hu⟩) _)
  fresh b := flags.new _ b.property
  old_flags := flags.old

/-- Exact coverage by the original Blocks interface, including an empty selection. -/
theorem selected_iff (flags : C.Flags F) (u : U) :
    C.interior u ↔ ∃ b i, i < (C.selected flags).blocks.width b ∧
      ((C.selected flags).blocks.grid b).Own i u := by
  constructor
  · rintro ⟨b,h,i,hi,hu⟩
    exact ⟨⟨b,h⟩,i,hi,hu⟩
  · rintro ⟨b,i,hi,hu⟩
    exact ⟨b.val,b.property,i,hi,hu⟩

end Candidates
end MISR.Walk.Overlay
