module
public import InstallTests

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]

noncomputable def flag : Classifier (Copy P X) := by
  classical
  exact fun e => decide (R.Adds e.1 e.2)

theorem flag_iff (z v : Copy P X) : R.flag (z,v) = true ↔ R.Adds z v := by
  classical
  simp [flag]

theorem flag_old (z v : Copy P X) (h : mate z = some v) : R.flag (z,v) = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  rw [R.adds_free ((R.flag_iff z v).mp e)] at h
  contradiction

theorem flag_swap (e : Copy P X × Copy P X) : R.flag e.swap = R.flag e := by
  obtain ⟨x,y⟩ := e
  apply Bool.eq_iff_iff.mpr
  change R.flag (y,x) = true ↔ _
  rw [R.flag_iff,R.flag_iff]
  exact ⟨R.adds_symm,R.adds_symm⟩

end MISR.Walk.Overlay.Plan.Round

