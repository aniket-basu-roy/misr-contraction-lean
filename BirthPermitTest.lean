module
public import BirthPermit
@[expose] public section

/-! The exact authorization test for marked moving pairs. -/
namespace MISR.Walk.Overlay.Plan.Round
open MISR.Integration.Destination MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Cyclic Marked Opened

variable {m n : ℕ} {J : Type} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {B : Plan J ℝ m L} (R : Round B)
    (a : Label J m n) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : MISR.Walk.Marked.Complete ℝ)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res)
    {t : {t // (B.pending a.1).cell a.2 t}}

variable (k : Fin m) (hk : (B.pending a.1).InternalAt a.2 k)

/-- Quantification over all runs agrees with the physical residue test.
The common cut, the completely omitted version, and fixed pairs are
handled separately and are excluded from this equivalence. -/
theorem marked_authorized_iff (keep : R.omitIndex a ≠ k)
    (mem : t ∈ ts) (both : Both (B:=B) a t.val)
    (moves : (B.pending a.1).coordinate j false t.val t.property ≠
      (B.pending a.1).coordinate j true t.val t.property)
    (uncut : ¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
      ((B.pending a.1).coordinate j true t.val t.property)) (v : Bool) :
    let H := B.pending a.1
    let e := (H.pair.tip v t.val,H.pair.tip (!v) t.val)
    let P := winners B a
    let S := R.system a A c ts res eq
    Authorized (R.originBook a A c ts res eq k hk) e ↔ P.atIdx (S.label e % P.size) ≠ k.val := by
  intro H e P S
  have he : R.flag e = true := R.return_flag (a:=a) ⟨t.val,v,both,rfl,rfl⟩
  constructor
  · rintro ⟨Q,⟨i,hi,who,_,zone⟩,inQ⟩
    change i < P.size at hi
    change P.atIdx i = k.val at who
    change Opened.zone P.size i Q.lo = Opened.zone P.size i Q.hi at zone
    obtain ⟨l,hl,jump⟩ := Q.singleJump inQ he
    have r : S.label e = max (Q.cell l) (Q.cell (l+1)) := by
      rw [jump]; exact Q.jump_label l hl
    have between : Q.lo < S.label e ∧ S.label e ≤ Q.hi := by
      rw [r]
      unfold Run.n at hl
      unfold Run.cell
      split <;> omega
    intro bad
    exact no_internal_cut zone _ between.1 between.2 (P.distinct _ _ (Nat.mod_lt _
      (Nat.zero_lt_of_lt hi)) hi (bad.trans who.symm))
  · intro safe
    obtain ⟨Q,one,jump⟩ := R.marked_run a A c ts res eq k hk mem both moves uncut v
    obtain ⟨i,hi,who⟩ := (winners_spec B a k).mpr hk
    have enabled : i ≠ R.skip a := by
      intro omitted
      rw [omitted] at who
      exact keep (Fin.ext ((R.skip_spec a (both false)).2.symm.trans who))
    have lbl : S.label e = Q.lo+1 := by
      change Q.jump 0 = e at jump
      rw [← jump,Q.jump_label _ (show 0 < Q.n by omega)]
      unfold Run.n at one
      unfold Run.cell
      split <;> omega
    have avoid : (Q.lo+1) % P.size ≠ i := by
      intro hit
      rw [lbl,hit] at safe
      exact safe who
    have yes : Q.permits k.val := by
      refine ⟨i,hi,who,enabled,?_⟩
      have stop : Q.hi = Q.lo+1 := by unfold Run.n at one; omega
      change zone P.size i Q.lo = zone P.size i Q.hi
      rw [stop,zone,if_neg avoid,Nat.add_zero]
    exact ⟨Q,yes,by change e ∈ Q.path; rw [Run.path,one,Opened.chain]; exact
      List.mem_append_right _ (List.mem_cons.mpr (.inl jump.symm))⟩

/-- The test is exactly the birth stamp on the installing display. -/
theorem marked_birth_iff (U : Displays B) (disp : U a = .moving A c ts res eq)
    (keep : R.omitIndex a ≠ k)
    (mem : t ∈ ts) (both : Both (B:=B) a t.val)
    (moves : (B.pending a.1).coordinate j false t.val t.property ≠
      (B.pending a.1).coordinate j true t.val t.property)
    (uncut : ¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
      ((B.pending a.1).coordinate j true t.val t.property)) (v : Bool) :
    let H := B.pending a.1
    let e := (H.pair.tip v t.val,H.pair.tip (!v) t.val)
    let w := R.birthStamp U a e
    R.physicalStamp U e = some w ∧ 0 < w.1.size ∧
    (Authorized (R.originBook a A c ts res eq k hk) e ↔ w.1.atIdx (w.2 % w.1.size) ≠ k.val) := by
  intro H e w
  refine ⟨R.physicalStamp_return U (a:=a) ⟨t.val,v,both,rfl,rfl⟩,
    Nat.zero_lt_of_lt (R.skip_spec a (both false)).1,?_⟩
  unfold w birthStamp
  rw [disp]
  exact R.marked_authorized_iff a A c ts res eq k hk keep mem both moves uncut v

end MISR.Walk.Overlay.Plan.Round
