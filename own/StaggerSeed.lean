module
public import StaggerGap

/-! # Realizing every starting coordinate. No orbit seed is assumed. -/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

variable (a : Label J m N) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : Complete X) (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res)

/-- A prescribed parameter in *any* cell of the interval determines a
valid orbit. Reversal acts on traversal indices, preserving the physical grid. -/
theorem run_through (b : {b // (A.candidates c ts res).keep b})
    (lo hi d : Nat) (hl : lo ≤ d) (hd : d ≤ hi) (stop : hi < b.val.cut.width)
    (x : X) (own : b.val.grid.Own d x) (rev : Bool) :
    ∃ Q : Run (R.system a A c ts res eq), Q.b = b ∧ Q.lo = lo ∧ Q.hi = hi ∧
      Q.rev = rev ∧ Q.point (if rev then hi-d else d-lo) = x := by
  have onto : ∀ y, ∃ z, b.val.grid.f z = y := by
    intro y
    let T := A.line c
    let r := b.val.part.dir
    refine ⟨T.map (!r) y,?_⟩
    change T.map r (T.map (!r) y) = y
    simpa only [Bool.not_not] using T.inv (!r) y
  obtain ⟨z,hz,hit⟩ := b.val.grid.seed_exists onto own
  let Q : Run (R.system a A c ts res eq) := ⟨b,z,hz,lo,hi,by omega,stop,rev⟩
  have e : Q.cell (if rev then hi-d else d-lo) = d := by
    change (if rev then hi - (if rev then hi-d else d-lo)
      else lo + (if rev then hi-d else d-lo)) = d
    cases rev <;> simp <;> omega
  refine ⟨Q,rfl,rfl,rfl,rfl,?_⟩
  rw [Run.point,e]
  exact hit

/-- In particular the intermediate endpoint case can be constructed
at every eligible boundary in either direction. -/
theorem through_endpoint (b : {b // (A.candidates c ts res).keep b})
    (lo : Nat) (stop : lo+2 < b.val.cut.width) (rev : Bool) :
    ∃ Q : Run (R.system a A c ts res eq), Q.b = b ∧ Q.lo = lo ∧ Q.n = 2 ∧
      Q.rev = rev ∧ Q.point 1 = ((R.system a A c ts res eq).grid Q.b).z (lo+1) := by
  obtain ⟨Q,hb,hl,hh,hr,p⟩ := R.run_through a A c ts res eq b lo (lo+2) (lo+1)
    (by omega) (by omega) stop _ (b.val.grid.endpoint _) rev
  refine ⟨Q,hb,hl,by unfold Run.n; omega,hr,?_⟩
  rw [show (if rev then lo+2-(lo+1) else lo+1-lo) = 1 by split <;> omega] at p
  rw [hb]
  exact p

end MISR.Walk.Overlay.Plan.Round

namespace MISR.Walk.Opened.Run
variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : System X C K m A M F} (Q : Run S)

/-- Repeated use of a return map must use different physical pairs.
Reversing the orientation of one pair preserves its label. -/
theorem distinct_pairs {w : Word C} (sub : Q.contains w) (multi : 2 ≤ hits F w)
    (i j : Nat) (hi : i < (w.filter F).length) (hj : j < (w.filter F).length)
    (lt : i < j) :
    (w.filter F)[i] ≠ (w.filter F)[j] ∧ (w.filter F)[i] ≠ (w.filter F)[j].swap := by
  obtain ⟨d,lim,read,_⟩ := Q.extract sub multi
  have x := hi
  have y := hj
  rw [Phase.filter_hits] at x y
  have ne : S.label (w.filter F)[i] ≠ S.label (w.filter F)[j] := by
    rw [read i hi,read j hj,Q.jump_label _ (by omega),Q.jump_label _ (by omega)]
    unfold n at lim
    unfold cell
    cases Q.rev <;> simp <;> omega
  refine ⟨fun e => ne (congrArg S.label e),fun e => ne ?_⟩
  rw [e]
  exact Nat.max_comm _ _

end MISR.Walk.Opened.Run

namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h

theorem no_pair_twice (k : Fin m) {w : Word (Copy P X)} (off : oldOffers out k.val w)
    (multi : 2 ≤ hits R.flag w) (i j : Nat)
    (hi : i < (w.filter R.flag).length) (hj : j < (w.filter R.flag).length) (lt : i < j) :
    (w.filter R.flag)[i] ≠ (w.filter R.flag)[j] ∧
      (w.filter R.flag)[i] ≠ (w.filter R.flag)[j].swap := by
  obtain ⟨a,p,_⟩ := R.locate U out h k off multi
  cases e : U a with
  | plain _ => rw [e] at p; exact False.elim p
  | moving A c ts res eq =>
    rw [e,phase] at p
    obtain ⟨Q,_,sub⟩ := p
    exact Q.distinct_pairs sub multi i j hi hj lt

end MISR.Walk.Overlay.Plan.Round

