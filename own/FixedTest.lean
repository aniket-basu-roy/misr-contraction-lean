module
public import ReturnOrder

/-!
# A singleton fixed return on a one-row strip

The atom consists of one pair at level 3, on opposite copies of the
same vertex. The old chart sends u to -u. The first pending leg reaches
the last slot of the strip, so their common strip parameter is -3.
-/
@[expose] public section
namespace MISR.Walk.Overlay.FixedTest

def row : Strip Int Unit Int where
  dom _ := True
  convex := by intro _ _ _ _ _ _ _; trivial
  d := 0
  panel _ := ()
  level _ u := -u
  port _ := true
  oriented _ _ := Or.inr (by intro x y _ _ le; change -y ≤ -x; omega)
  inject := by intro _ _ x y _ _ eq; change -x = -y at eq; omega
  image := by intro _ _ _ y _ _ _ _ _; exact ⟨-y,trivial,by change -(-y) = y; omega⟩
  cyclic := false

def layers (_ : Nat) : Layer Int Unit Int 1 (fun _ => none) where
  rows _ := row
  separate := by
    intro s i t k _ _ hi hk _ _ diff
    have h : i = k := (Nat.eq_zero_of_le_zero hi).trans (Nat.eq_zero_of_le_zero hk).symm
    exact (diff.elim (fun ne => ne (Subsingleton.elim s t)) (fun ne => ne h)).elim
  links := by intro _ _ _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
  cyclicWords _ _ := False

def pending : Pending Int 2 layers where
  pair := {
    dom := fun x => x = 3
    convex := point_convex _
    panel := fun _ => ()
    port := id
    level := fun _ x => x
    order := fun _ => Or.inl (by intro x y _ _ le; exact le)
    inject := by intro _ _ _ _ _ e; exact e }
  free := by intros; rfl
  covered := by
    rintro _ rfl r j _
    exact ⟨0,0,-3,Nat.le_refl 0,trivial,by rfl⟩
  path := by intro _ _ _ _ _ _ _ _ _; rfl

def key : Signature 2 1 := fun _ r => (0,!r)

theorem full : pending.FullLegs := by
  rintro r a b c ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ l h
  change x = 3 at hx
  change y = 3 at hy
  change x ≤ b at l
  change b ≤ y at h
  exact ⟨b,by change b = 3; omega,rfl⟩

theorem signed : ∃ σ : PortSigns Unit, row.SignedBy σ ∧ pending.pair.SignedBy σ :=
  ⟨⟨fun _ r => r,by intros; rfl⟩,by intro _ hi; exact False.elim (Nat.not_lt_zero _ hi),
    by intro _ _ _ _; rfl⟩

theorem cell (x : Int) : pending.cell key x ↔ x = 3 := by
  refine ⟨fun h => h.1,?_⟩
  rintro rfl
  refine ⟨rfl,fun j r => ⟨rfl,-3,trivial,?_⟩⟩
  cases r <;> rfl

theorem conflict : pending.InternalAt key 0 :=
  ⟨0,-3,true,false,true,3,3,rfl,trivial,(cell 3).mpr rfl,(cell 3).mpr rfl,rfl,rfl⟩

theorem image (r : Bool) (u : Int) : pending.imageAt key 0 r u ↔ u = -3 := by
  apply Iff.trans (pending.imageAt_iff key 0 r u)
  constructor
  · rintro ⟨_,x,hx,e⟩
    have h := (cell x).mp hx
    change x = -u at e
    omega
  · rintro rfl
    exact ⟨trivial,3,(cell 3).mpr rfl,rfl⟩

theorem singleton (u : Int) : pending.overlap key 0 u ↔ u = -3 := by
  simp only [Pending.overlap,image,and_self]

theorem address (r : Bool) : conflict.addr r (-3) = 3 :=
  (cell _).mp (conflict.inside ((singleton _).mpr rfl) r)

theorem fixed : conflict.rho false (-3) = -3 ∧
    conflict.addr false (-3) = conflict.addr true (-3) := by
  have same := (address false).trans (address true).symm
  exact ⟨(conflict.fixed_iff ((singleton _).mpr rfl)).mpr same,same⟩

end MISR.Walk.Overlay.FixedTest
