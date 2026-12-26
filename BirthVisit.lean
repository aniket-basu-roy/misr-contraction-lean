module
public import BirthLedger
@[expose] public section
namespace MISR.Integration.Destination.Native.Birth
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Required
open Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement Lax610153.Update
open Lax610153.Spines Lax610153.Combs
open Lax610153.StripFamily (protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

open Lax610153.Versions (Record)
open Lax610153Proofs
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round
open MISR.Walk.Marked MISR.Walk.Opened

/-- A birth names a physical event and the construction installing it.
There is no parameter for a chosen family, phase, or boundary label. -/
structure Start (m : ℕ) where
  B : Cell
  A : Source B
  R : Ranges
  j : Rod
  e : Tick × Tick
  actual : ActualEdge A R j e
  J : Type
  n : ℕ
  mate : Tick → Option Tick
  L : ℕ → Space n mate
  plan : Plan J ℝ m L
  Q : Round plan
  U : Displays plan
  l : Label J m n
  birth : ReturnAt plan l e

variable {m : ℕ}
noncomputable def Start.stamp (a : Start m) := a.Q.birthStamp a.U a.l a.e

structure Visit (a : Start m) where
  T : Source a.B
  V : Ranges
  mate : Tick → Option Tick
  τ : Stamps m
  history : Trace a.j m a.A a.R a.Q.next (a.Q.physicalStamp a.U) T V mate τ
  f : Tick × Tick
  physical : ActualEdge T V a.j f
  rev : Bool

variable {a : Start m} (z : Visit a)

def Visit.edge := if z.rev then z.f.swap else z.f

theorem Visit.read : z.τ z.edge = some a.stamp := by
  obtain ⟨f,h,_,_,u,v⟩ := z.history.read a.actual
    (new_pair a.Q a.birth) (new_pair a.Q (birth_reverse a.birth))
  have eq := h.unique z.physical
  subst f
  rw [Visit.edge]
  split
  · rw [v,a.Q.physicalStamp_swap]
    exact a.Q.physicalStamp_return a.U a.birth
  · rw [u]
    exact a.Q.physicalStamp_return a.U a.birth

theorem Visit.agree (w : Visit a) : z.τ z.edge = w.τ w.edge := z.read.trans w.read.symm

/-- The residue test on the record read at the current physical edge. -/
def Visit.marked (v : ℕ) : Prop :=
  ∃ P : Versions m, ∃ n, z.τ z.edge = some (P,n) ∧ 0 < P.size ∧ P.atIdx (n % P.size) = v

theorem Visit.paid (v : ℕ) : z.marked v ↔
    0 < a.stamp.1.size ∧ a.stamp.1.atIdx (a.stamp.2 % a.stamp.1.size) = v := by
  unfold Visit.marked
  rw [z.read]
  constructor
  · rintro ⟨P,n,h,pos,hit⟩
    rw [Option.some.inj h]
    exact ⟨pos,hit⟩
  · exact fun h => ⟨_,_,rfl,h⟩

theorem Visit.single {w : Visit a} {v u : ℕ} (x : z.marked v) (y : w.marked u) :
    v = u := ((z.paid v).mp x).2.symm.trans ((w.paid u).mp y).2

/-- Compare a current record with an actual one-jump native permission
at installation. The orientation of the visit can differ from the run. -/
theorem Visit.native_iff {j : Fin m} (A : Charts (a.plan.pending a.l.1) a.l.2 j)
    (c : MISR.Walk.Marked.Complete ℝ) (ts : List {t // (a.plan.pending a.l.1).cell a.l.2 t}) (res : Fin m)
    (eq : a.plan.batch a.l = A.batch c ts res)
    (u : a.U a.l = .moving A c ts res eq)
    (Q : Opened.Run (a.Q.system a.l A c ts res eq))
    (one : Q.n = 1) (mem : a.e ∈ Q.path) (i : ℕ) :
    let S := a.Q.system a.l A c ts res eq
    i < (S.family Q.b).size → i ≠ S.omitted Q.b →
      (z.marked ((S.family Q.b).atIdx i) ↔ ¬ Q.permits ((S.family Q.b).atIdx i)) := by
  intro S valid active
  obtain ⟨_,stamp,t,ht,_,label,_,_⟩ :=
    a.Q.birth_run a.U a.l A c ts res eq u Q mem (a.Q.return_flag a.birth)
  have last : Q.hi = Q.lo + 1 := by unfold Opened.Run.n at one; omega
  have step : max (Q.cell t) (Q.cell (t+1)) = Q.lo + 1 := by
    unfold Opened.Run.cell
    split <;> omega
  rw [z.paid,Start.stamp,stamp,label,step,Q.cut_one one valid active]
  have pos := Nat.zero_lt_of_lt valid
  exact ⟨fun h => (S.family Q.b).distinct _ _ (Nat.mod_lt _ pos) valid h.2,
    fun h => ⟨pos,congrArg (S.family Q.b).atIdx h⟩⟩

end MISR.Integration.Destination.Native.Birth
