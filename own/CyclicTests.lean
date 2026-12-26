module
public import CyclicHistory

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

namespace Test

def pin (n : Nat) (b : Bool) : Copy Unit Nat := (((),n),b)

def jump (n : Nat) := (pin n true,pin (n+1) false)

/-- One row with the unused outside copies absent. -/
def keep (z : Copy Unit Nat) : Option (Copy Unit Nat) :=
  if z = pin 0 false ∨ z = pin 2 true then none else some z

theorem keep_eq {a b : Copy Unit Nat} (h : keep a = some b) : a = b := by
  unfold keep at h
  split at h
  · contradiction
  · exact Option.some.inj h

def transfer : Transfer Unit Nat where
  send := keep
  inj := fun _ _ _ h g => (keep_eq h).trans (keep_eq g).symm
  level := by
    intro z v a b h g e
    rw [keep_eq h,keep_eq g,e]

theorem bad_extremes :
    ¬ Joined transfer.send (pin 0 false) ∧ ¬ Joined transfer.send (pin 2 true) ∧
      Joined transfer.send (pin 1 false) ∧
      splitPath transfer.send [jump 0,jump 1] = [[jump 0,jump 1]] := by
  refine ⟨?_,?_,⟨pin 1 false,rfl,rfl⟩,by decide +kernel⟩
  · rintro ⟨y,h,_⟩
    contradiction
  · rintro ⟨y,h,_⟩
    contradiction

/-- Split the surviving switch by moving one of its ports. -/
def separate (z : Copy Unit Nat) : Option (Copy Unit Nat) :=
  if z = pin 1 true then some (pin 3 true) else
    if z.1.2 ≤ 2 then keep z else none

theorem split_middle :
    splitPath separate [jump 0,jump 1] = [[jump 0],[(pin 3 true,pin 2 false)]] ∧
    ¬ Switches flip [jump 0,(pin 3 true,pin 2 false)] := by
  refine ⟨by decide +kernel,fun h => ?_⟩
  have : (1:Nat) = 3 := congrArg (fun z : Copy Unit Nat => z.1.2) h.1
  contradiction

end Test

end MISR.Walk.Overlay.Cyclic

namespace MISR.Walk.Opened.Test

theorem cropped_permissions (i : Nat) :
    (strip.offers i word ↔ (two false).permits i) ∧
    (strip.offers i (back word) ↔ (two true).permits i) := by
  exact ⟨(two false).crop_iff cropped rfl (by decide +kernel) i,
         (two true).crop_iff cropped_back rfl (by decide +kernel) i⟩

end MISR.Walk.Opened.Test

