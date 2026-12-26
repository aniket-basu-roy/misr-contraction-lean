module
public import ImprovedRetention
@[expose] public section

/-! Prepending a single genuine round to an independently elected suffix.
The suffix is charged for the outstanding backlog exactly once. -/
namespace MISR.Integration.Iteration
open MISR.Cost

def push (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => n
  | i + 1 => f i

theorem sum_push (n : Nat) (f : Nat → Nat) (t : Nat) :
    sumLt (push n f) (t + 1) = n + sumLt f t := by
  induction t with
  | zero => simp [sumLt,push]
  | succ t ih =>
    rw [sumLt,ih,push,Nat.add_assoc]; rfl

variable {M t : Nat} (h : RoundStats M 1) (b : RoundStats M t)

def prepend (eq : h.pending 1 = b.pending 0) : RoundStats M (t+1) where
  pending := push (h.pending 0) b.pending
  cut := push (h.cut 0) b.cut
  interior := push (h.interior 0) b.interior
  selected := push (h.selected 0) b.selected
  charged := push (h.charged 0) b.charged
  partition i hi := by
    cases i with
    | zero => simpa only [push,eq] using h.partition 0 (Nat.succ_pos 0)
    | succ i => exact b.partition i (Nat.lt_of_succ_lt_succ hi)
  cutMass i hi := by
    cases i with
    | zero => exact h.cutMass 0 (Nat.succ_pos 0)
    | succ i => exact b.cutMass i (Nat.lt_of_succ_lt_succ hi)
  priority i hi := by
    cases i with
    | zero => simpa only [push,eq] using h.priority 0 (Nat.succ_pos 0)
    | succ i => exact b.priority i (Nat.lt_of_succ_lt_succ hi)
  omissions i hi := by
    cases i with
    | zero => exact h.omissions 0 (Nat.succ_pos 0)
    | succ i => exact b.omissions i (Nat.lt_of_succ_lt_succ hi)

theorem bill (eq : h.pending 1 = b.pending 0) :
    let a := prepend h b eq
    sumLt a.charged (t+1) + M * a.pending (t+1) =
      h.charged 0 + (sumLt b.charged t + M * b.pending t) := by
  change sumLt (push (h.charged 0) b.charged) (t+1) + M * b.pending t = _
  rw [sum_push,Nat.add_assoc]

def empty (M n : Nat) : RoundStats M 0 where
  pending _ := n
  cut _ := 0
  interior _ := 0
  selected _ := 0
  charged _ := 0
  partition _ h := (Nat.not_lt_zero _ h).elim
  cutMass _ h := (Nat.not_lt_zero _ h).elim
  priority _ h := (Nat.not_lt_zero _ h).elim
  omissions _ h := (Nat.not_lt_zero _ h).elim

end MISR.Integration.Iteration
