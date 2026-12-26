module
public import ReturnRange
public import PortOrder

/-!
# Orientations of inverse addresses and the physical return
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending.InternalAt

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
    {H : Pending D m L} {s : Signature m N} {j : Fin m}
variable (R : H.InternalAt s j) [Std.IsLinearOrder U] [Std.IsLinearOrder Y]

theorem rho_order (σ : PortSigns P)
    (links : ((L j.val).rows (s j false).1).SignedBy σ)
    (pair : H.pair.SignedBy σ) (r : Bool) {u v : U}
    (hu : H.imageAt s j r u) (hv : H.imageAt s j r v) :
    R.rho r u ≤ R.rho r v ↔ u ≤ v := by
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  rw [R.rho_coordinate r hx,R.rho_coordinate r hy]
  obtain ⟨a,b,_⟩ := (H.conflict_iff s j).mp R
  have p := H.same_order s j a b σ links pair x y hx hy
  cases r
  · exact p.symm
  · exact p

theorem addr_order [Std.IsLinearOrder D] (r : Bool) :
    Oriented (H.imageAt s j r) (R.addr r) := by
  rcases H.coordinate_order s j r with up|down
  · left
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ h
    rw [R.addr_of_coordinate r hx,R.addr_of_coordinate r hy]
    rcases (Std.le_total : x ≤ y ∨ y ≤ x) with a|b
    · exact a
    · have e := H.coordinate_inj j r hx hy (Std.le_antisymm h (up y x hy hx b))
      rw [e]; exact Std.le_refl _
  · right
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ h
    rw [R.addr_of_coordinate r hx,R.addr_of_coordinate r hy]
    rcases (Std.le_total : y ≤ x ∨ x ≤ y) with a|b
    · exact a
    · have e := H.coordinate_inj j r hx hy (Std.le_antisymm h (down x y hx hy b))
      rw [e]; exact Std.le_refl _

/-- Both inverse addresses have the same relative order, also for a
singleton. No orientation is inferred by sampling two distinct points. -/
theorem addr_same_order [Std.IsLinearOrder D] (σ : PortSigns P)
    (links : ((L j.val).rows (s j false).1).SignedBy σ)
    (pair : H.pair.SignedBy σ) {u v : U} (hu : H.overlap s j u) (hv : H.overlap s j v) :
    R.addr false u ≤ R.addr false v ↔ R.addr true u ≤ R.addr true v := by
  have reflect (r : Bool) {x y : U}
      (hx : H.imageAt s j r x) (hy : H.imageAt s j r y)
      (inc : ∀ ⦃a b⦄, H.imageAt s j r a → H.imageAt s j r b → a ≤ b →
        R.addr r a ≤ R.addr r b) :
      R.addr r x ≤ R.addr r y ↔ x ≤ y := by
    refine ⟨fun h => ?_,inc hx hy⟩
    rcases (Std.le_total : x ≤ y ∨ y ≤ x) with l|l
    · exact l
    · rw [R.addr_inj r hx hy (Std.le_antisymm h (inc hy hx l))]; exact Std.le_refl _
  have reflect_rev (r : Bool) {x y : U}
      (hx : H.imageAt s j r x) (hy : H.imageAt s j r y)
      (dec : ∀ ⦃a b⦄, H.imageAt s j r a → H.imageAt s j r b → a ≤ b →
        R.addr r b ≤ R.addr r a) :
      R.addr r x ≤ R.addr r y ↔ y ≤ x := by
    refine ⟨fun h => ?_,dec hy hx⟩
    rcases (Std.le_total : y ≤ x ∨ x ≤ y) with l|l
    · exact l
    · rw [R.addr_inj r hx hy (Std.le_antisymm h (dec hx hy l))]; exact Std.le_refl _
  have carry {w : U} (h : H.overlap s j w) :
      R.addr true w = R.addr false (R.rho true w) :=
    (R.rho_iff true h.2 (R.rho_image true h.2)).mp rfl
  rw [carry hu,carry hv]
  have a := R.rho_image true hu.2
  have b := R.rho_image true hv.2
  rcases R.addr_order false with p|p
  · rw [reflect false hu.1 hv.1 p,reflect false a b p]
    exact (R.rho_order σ links pair true hu.2 hv.2).symm
  · rw [reflect_rev false hu.1 hv.1 p,reflect_rev false a b p]
    exact (R.rho_order σ links pair true hv.2 hu.2).symm

end MISR.Walk.Overlay.Pending.InternalAt
