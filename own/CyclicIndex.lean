module
public import CyclicGraph
public import CyclicNumber
public import CyclicEvent
public import CyclicUniform

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

namespace Transfer
variable (T : Transfer P X)

/-- This totalization is evaluated only at proved transferred copies. -/
def port (z : Copy P X) := (T.send z).getD z

def push (u : Word (Copy P X)) : Word (Copy P X) :=
  u.map fun e => (T.port e.1,T.port e.2)

theorem port_eq {z : Copy P X} (h : Joined T.send z) : T.send z = some (T.port z) := by
  obtain ⟨y,p,_⟩ := h
  simp [port,p]

theorem port_flip {z : Copy P X} (h : Joined T.send z) : flip (T.port z) = T.port (flip z) := by
  obtain ⟨y,p,q⟩ := h
  simp [port,p,q]

theorem push_carries {w : Word (Copy P X)}
    (live : ∀ e ∈ w, Joined T.send e.1 ∧ Joined T.send e.2) : Carries T.send w (T.push w) := by
  induction w with
  | nil => exact True.intro
  | cons e w ih =>
    obtain ⟨a,b⟩ := live e (by simp)
    exact ⟨T.port_eq a,T.port_eq b,ih fun f hf => live f (by simp [hf])⟩

theorem push_switches {w : Word (Copy P X)} (sw : Switches flip w)
    (live : ∀ e ∈ w, Joined T.send e.2) : Switches flip (T.push w) := by
  induction w with
  | nil => exact True.intro
  | cons e w ih =>
    cases w with
    | nil => exact True.intro
    | cons f w =>
      refine ⟨?_,ih sw.2 fun z hz => live z (by simp [hz])⟩
      change flip (T.port e.2) = T.port f.1
      rw [T.port_flip (live e (by simp)),sw.1]

end Transfer
variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

namespace Book
variable {S : Strip X P X} (D : Book m i S) (T : Transfer P X)
    (V : X → Prop) (Q : Run D.system)

/-- Numbering from the two physical jump ports. For a forward traversal
these are the first exit and last entry. Reverse traversal exchanges
the low and high cell. Only needed on runs with a jump. -/
def portAt (j : Nat) := if j = 0 then Q.exit j else Q.entry j

noncomputable def number (j : Nat) :=
  D.system.postOwner T.send (T.port (D.portAt Q j))

def inside := ∀ e ∈ Q.path, D.Arc V e

theorem jump_mem (j : Nat) (lt : j < Q.n) : Q.jump j ∈ Q.path := by
  have step (a n : Nat) (l : a ≤ j) (h : j < a+n) :
      Q.jump j ∈ chain Q.part Q.jump a n := by
    induction n generalizing a with
    | zero => omega
    | succ n ih =>
      rw [chain]
      apply List.mem_append_right
      by_cases e : j = a
      · rw [e]; simp
      exact List.mem_cons_of_mem _ (ih (a+1) (by omega) (by omega))
  exact step 0 Q.n (by omega) (by omega)

theorem inside_live (intact : Intact T.send S V) (h : D.inside V Q) :
    ∀ e ∈ Q.path, Joined T.send e.1 ∧ Joined T.send e.2 := by
  intro e he
  have a := D.rows (h _ he)
  exact ⟨intact.at_row (a _ (.inl rfl)),intact.at_row (a _ (.inr rfl))⟩

theorem number_eq (intact : Intact T.send S V) (h : D.inside V Q)
    (pos : 0 < Q.n) (j : Nat) (le : j ≤ Q.n) : D.number T Q j = Q.cell j := by
  have live := D.inside_live T V Q intact h
  have joint : Joined T.send (D.portAt Q j) := by
    rw [portAt]
    split
    · exact (live _ (D.jump_mem Q j (by omega))).1
    · have p := (live _ (D.jump_mem Q (j-1) (by omega))).2
      change Joined T.send (Q.entry (j-1+1)) at p
      rwa [show j-1+1 = j by omega] at p
  rw [number,D.system.post_owner T.inj (T.port_eq joint),portAt]
  split
  · exact D.system.owner_pin _ (Q.valid le) (Q.owned j)
  · exact D.system.owner_pin _ (Q.valid le) (Q.owned j)

/-- The ordinal and modulus are inherited. The two cell numbers are
looked up at the images of the actual used ports. -/
def samePhase :=
  ∃ k, k < (D.system.family Q.b).size ∧ (D.system.family Q.b).atIdx k = i ∧
    k ≠ D.system.omitted Q.b ∧
    zone (D.system.family Q.b).size k (D.number T Q 0) =
      zone (D.system.family Q.b).size k (D.number T Q Q.n)

theorem same_iff (intact : Intact T.send S V) (h : D.inside V Q)
    (pos : 0 < Q.n) : D.samePhase T Q ↔ Q.permits i := by
  unfold samePhase Run.permits
  rw [D.number_eq T V Q intact h pos 0 (by omega),D.number_eq T V Q intact h pos Q.n (by omega)]
  have ord := Q.order
  have lim : Q.hi - Q.n = Q.lo ∧ Q.lo + Q.n = Q.hi := by unfold Run.n; omega
  cases r : Q.rev
  · simp [Run.cell,r,lim.2]
  · simp only [Run.cell,r,ite_true,Nat.sub_zero,lim.1]
    exact exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => eq_comm

end Book

end MISR.Walk.Overlay.Cyclic

