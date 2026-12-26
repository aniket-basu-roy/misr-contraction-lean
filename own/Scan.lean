module
public import Schedule

/-! # Scanning the successive marks with a strict stopping test

Comparison and evaluation suffice for this loop once an oriented component
and its two extreme marks are supplied. The classical stopping time appears
only in the termination proof.
-/
@[expose] public section
namespace MISR.Walk.Marked
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    {T : Auto X} {M : List X}
namespace Component
variable (C : Component T M) (c : Complete X)

theorem done_iff (i : Nat) : C.b < C.grid.z i ↔ C.count c ≤ i := by
  constructor
  · intro h
    exact Nat.le_of_not_gt (fun lt => Std.not_le.mpr h (C.minimal c lt))
  · intro hi
    rcases Nat.eq_or_lt_of_le hi with e|lt
    · rw [← e]; exact C.passed c
    · exact Std.lt_trans (C.passed c) (C.grid.below_later_mark
        (C.grid.endpoint (C.count c)) lt)

variable [DecidableLT X]

def scan (C : Component T M) (c : Complete X) (i : Nat) : Nat :=
  if C.b < C.grid.z i then i else C.scan c (i+1)
termination_by C.count c - i
decreasing_by
  have h : ¬ C.count c ≤ i := fun g => by
    have := (C.done_iff c i).mpr g
    contradiction
  omega

theorem scan_eq (i : Nat) (hi : i ≤ C.count c) : C.scan c i = C.count c := by
  rw [scan]
  split
  · next h => exact Nat.le_antisymm hi ((C.done_iff c i).mp h)
  · next h =>
    have a : ¬ C.count c ≤ i := fun e => h ((C.done_iff c i).mpr e)
    exact scan_eq (i+1) (by omega)
termination_by C.count c - i
decreasing_by omega

def elementary := (List.range (C.scan c 0)).map (fun i => (C.grid.z i,C.grid.z (i+1)))

theorem length : (C.elementary c).length = C.count c := by
  simp [elementary,C.scan_eq c 0 (Nat.zero_le _)]

theorem emitted (a b : X) : (a,b) ∈ C.elementary c ↔
    ∃ i, i < C.count c ∧ C.grid.z i = a ∧ C.grid.z (i+1) = b := by
  simp [elementary,C.scan_eq c 0 (Nat.zero_le _)]

theorem exact_coverage (x : X) :
    (∃ e ∈ C.elementary c, e.1 ≤ x ∧ x < e.2) ↔ C.a ≤ x ∧ x < C.grid.z (C.count c) := by
  rw [← C.union_iff c x]
  constructor
  · rintro ⟨⟨a,b⟩,mem,l,h⟩
    obtain ⟨i,hi,rfl,rfl⟩ := (C.emitted c a b).mp mem
    exact ⟨i,hi,Std.not_lt.mpr l,h⟩
  · rintro ⟨i,hi,l,h⟩
    exact ⟨(_,_),(C.emitted c _ _).mpr ⟨i,hi,rfl,rfl⟩,Std.not_lt.mp l,h⟩

end Component
end MISR.Walk.Marked
