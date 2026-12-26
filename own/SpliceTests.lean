module
public import SpliceParts

/-! # A singleton splice within one old primitive list

Take the ReversedPath example. Use the old list 0 at two distinct old
parameters, -1 and 1, traversing both pieces in reverse row order. Their
joined copies have the same level -1 on different panels. The unused
middle parameter 0 is still available as a complementary singleton.
-/
@[expose] public section
namespace MISR.Walk.Overlay.SpliceTests
open ReversedPath

def part (u : Int) (h : unit u) : Strip.Chart (row 0) (fun t => t = (0 : Int)) where
  toOld _ := u
  inside _ _ := h
  orient := Or.inl (fun _ _ _ _ _ => Std.le_refl _)
  inj := fun _ _ ht hu _ => ht.trans hu.symm
  full := by
    rintro _ y _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ hy yh
    exact ⟨0,rfl,Std.le_antisymm hy yh⟩

def left := part (-1) (by unfold unit; decide)
def right := part 1 (by unfold unit; decide)
def out := left.join right (point_convex 0) false true

def update (z : Copy Panel Int) : Option (Copy Panel Int) :=
  if z.1.1.1 = 0 ∧ z.1.1.2 = z.2 ∧ z.1.2 = -1 then
    some (((0,!z.1.1.2),-1),!z.2)
  else mate z

theorem retained : (row 0).Linked update := by
  intro t _ i hi
  change i < 1 at hi
  have h : i = 0 := by omega
  subst i
  simp [Strip.entry, flip, update, row, mate]

theorem linked : out.Linked update := by
  apply left.join_linked right (point_convex 0) false true retained retained
  exact fun _ _ => ⟨rfl,rfl⟩

theorem reversed :
    out.d = 3 ∧ (∀ t, out.dom t ↔ t = 0) ∧
    out.entry 0 0 = (((0,true),1),true) ∧
    out.entry 0 1 = (((0,false),-1),true) ∧
    out.entry 0 2 = (((0,true),-1),true) ∧
    out.entry 0 3 = (((0,false),1),true) :=
  ⟨rfl,fun _ => Iff.rfl,rfl,rfl,rfl,rfl⟩

theorem unique (i j : Nat) (hi : i ≤ out.d) (hj : j ≤ out.d)
    (eq : (out.entry 0 i).1 = (out.entry 0 j).1) : i = j := by
  have check : ∀ i j : Fin 4,
      (out.entry 0 i.val).1 = (out.entry 0 j.val).1 → i.val = j.val := by decide
  rw [reversed.1] at hi hj
  exact check ⟨i,by omega⟩ ⟨j,by omega⟩ eq

theorem remaining (u : Int) (h : unit u) : (u ≠ left.toOld 0 ∧ u ≠ right.toOld 0) ↔ u = 0 := by
  change (u ≠ -1 ∧ u ≠ 1) ↔ u = 0
  unfold unit at h
  omega

end MISR.Walk.Overlay.SpliceTests
