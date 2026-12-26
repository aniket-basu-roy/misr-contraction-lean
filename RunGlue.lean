module
public import BirthResult
@[expose] public section

/-! Deterministic edges of permitted native runs glue. To continue past
the last cell of a prefix, a new edge must be a jump since its source
is free in the old matching. Pin uniqueness gives the same physical
block, orientation and cell, so the next cell stays within the phase. -/
namespace MISR.Integration.Destination.Native
open Lax610153.TimeRanges (Tick)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Opened

namespace RunGlue
variable {X C K : Type} [LT X] {m i : ℕ} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : Opened.System X C K m A M F}
    {mate : C → Option C} {w : Word C}

private theorem chainSnoc (part : ℕ → Word C) (jump : ℕ → C × C) (a n : ℕ) :
    chain part jump a (n+1) =
      chain part jump a n ++ jump (a+n) :: part (a+n+1) := by
  induction n generalizing a with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,ih (a+1),chain.eq_2 part jump a n]
    simp only [List.append_assoc,List.cons_append,show a+1+n = a+(n+1) by omega]

private theorem terminalMove (t : C) (x u : Word C) (e : C × C) :
    terminal M t (x ++ e :: u) = terminal M e.2 u := by
  induction x generalizing t with
  | nil => rfl
  | cons a x ih => exact ih a.2

private theorem chainEnd (R : Run S) (a n : ℕ) (lim : a+n ≤ R.n) :
    terminal M (R.entry a) (chain R.part R.jump a n) = R.exit (a+n) := by
  induction n generalizing a with
  | zero => exact (R.data a lim).2.2.2.1
  | succ n ih =>
    rw [chain,terminalMove,show a+(n+1) = a+1+n by omega]
    exact ih (a+1) (by omega)

theorem endPin (R : Run S) {x : Word C} {e : C × C} (eq : R.path = x ++ [e]) :
    M.opp e.2 = R.exit R.n := by
  have h := chainEnd R 0 R.n (by omega)
  change terminal M (R.entry 0) R.path = R.exit (0+R.n) at h
  rw [eq,terminalMove,Nat.zero_add] at h
  exact h

private theorem followMate {t : C} (f : Follows M t w) {e : C × C} (he : e ∈ w) :
    M.mate e.1 = some e.2 := by
  induction w generalizing t with
  | nil => contradiction
  | cons x w ih =>
    rcases List.mem_cons.mp he with rfl|tail
    · rw [f.1]; exact f.2.1
    · exact ih f.2.2 tail

private theorem freeJumpAux (Q : Run S) {e : C × C} (free : M.mate e.1 = none)
    (a n : ℕ) (lim : a+n ≤ Q.n) (he : e ∈ chain Q.part Q.jump a n) :
    ∃ j < Q.n, e = Q.jump j := by
  induction n generalizing a with
  | zero =>
    have hit := followMate (Q.data a lim).2.2.1 he
    rw [free] at hit
    contradiction
  | succ n ih =>
    rw [chain,List.mem_append,List.mem_cons] at he
    rcases he with h|h|h
    · have hit := followMate (Q.data a (by omega)).2.2.1 h
      rw [free] at hit
      contradiction
    · exact ⟨a,by omega,h⟩
    · exact ih (a+1) (by omega) h

theorem freeJump (Q : Run S) {e : C × C} (he : e ∈ Q.path)
    (free : M.mate e.1 = none) : ∃ j < Q.n, e = Q.jump j :=
  freeJumpAux Q free 0 Q.n (by omega) he

/-- At a joint, the native block and the physical cell are both forced. -/
theorem samePin (R Q : Run S) {j : ℕ} (hj : j < Q.n)
    (adj : R.exit R.n = Q.exit j) :
    R.b = Q.b ∧ R.rev = Q.rev ∧ R.cell R.n = Q.cell j := by
  have h := S.unique _ _ _ _ _ _ _ _ (R.valid (j:=R.n) le_rfl) (Q.valid (j:=j) hj.le)
    (R.owned _) (Q.owned _) adj
  have rev : R.rev = Q.rev := by simpa using congrArg Bool.not h.2.1
  have own := congrArg S.owner adj
  rw [Run.exit,Run.exit,S.owner_pin _ (R.valid le_rfl) (R.owned _),
    S.owner_pin _ (Q.valid hj.le) (Q.owned _)] at own
  exact ⟨h.1,rev,own⟩

/-- Add a cell at the outgoing end without changing the current seed.
Its direction determines whether the low or the high index moves. -/
theorem grow (R Q : Run S) (rp : R.permits i) (qp : Q.permits i)
    {j : ℕ} (hj : j < Q.n) (adj : R.exit R.n = Q.exit j) :
    ∃ T : Run S, T.permits i ∧ ∃ f : C × C, ∃ z, T.path = R.path ++ f :: z ∧ f.1 = R.exit R.n := by
  obtain ⟨b,rev,cell⟩ := samePin R Q hj adj
  obtain ⟨k,valid,who,active,zoneR⟩ := rp
  obtain ⟨l,validQ,whoQ,_,zoneQ⟩ := qp
  rw [← b] at validQ whoQ zoneQ
  have kl := (S.family R.b).distinct k l valid validQ (who.trans whoQ.symm)
  subst l
  have ord := R.order
  have stop := Q.stop
  rw [← b] at stop
  unfold Run.cell Run.n at cell
  unfold Run.n at hj
  rw [← rev] at cell
  let lo := if R.rev then R.lo-1 else R.lo
  let hi := if R.rev then R.hi else R.hi+1
  have lim : hi < S.width R.b := by
    have h := R.stop
    unfold hi
    cases d : R.rev <;> simp [d] at cell ⊢ <;> omega
  let T : Run S := ⟨R.b,R.x,R.seed,lo,hi,by unfold lo hi; split <;> omega,lim,R.rev⟩
  have len : T.n = R.n + 1 := by
    unfold Run.n
    dsimp only [T,lo,hi]
    cases d : R.rev <;> simp [d] at cell ⊢ <;> omega
  have perm : T.permits i := by
    refine ⟨k,valid,who,active,(zone_iff T.order).mpr ?_⟩
    intro t a d
    change lo < t at a
    change t ≤ hi at d
    by_cases within : R.lo < t ∧ t ≤ R.hi
    · exact no_internal_cut zoneR t within.1 within.2
    unfold lo at a
    unfold hi at d
    apply no_internal_cut zoneQ t <;> cases r : R.rev <;> simp [r] at cell a d <;> omega
  have eq (d : ℕ) : T.cell d = R.cell d := by
    unfold Run.cell
    dsimp only [T,lo,hi]
    split <;> rfl
  have pt (d : ℕ) : T.point d = R.point d := by rw [Run.point,eq]; rfl
  have parts : T.part = R.part := by
    funext d
    rw [Run.part,pt]; rfl
  have jumps : T.jump = R.jump := by
    funext d
    rw [Run.jump,Run.exit,Run.entry,pt,pt]; rfl
  refine ⟨T,perm,R.jump R.n,R.part (R.n+1),?_,rfl⟩
  rw [Run.path,len,parts,jumps,chainSnoc,Nat.zero_add]
  rfl

variable (det : ∀ Q : Run S, Q.permits i → ∀ e ∈ Q.path, mate e.1 = some e.2)
include det

private theorem step (R : Run S) (rp : R.permits i) {e f : C × C} {x y : Word C}
    (eq : R.path = x ++ e :: y) (link : M.opp e.2 = f.1)
    (occ : ∃ Q : Run S, Q.permits i ∧ f ∈ Q.path) :
    ∃ T : Run S, T.permits i ∧ ∃ z, T.path = x ++ e :: f :: z := by
  obtain ⟨Q,qp,hf⟩ := occ
  have ext : ∃ T : Run S, T.permits i ∧ ∃ g z, T.path = x ++ e :: g :: z := by
    cases y with
    | cons g z => exact ⟨R,rp,g,z,eq⟩
    | nil =>
      have pin : R.exit R.n = f.1 := (endPin R eq).symm.trans link
      have free : M.mate f.1 = none := by
        rw [← pin]
        exact (R.data R.n le_rfl).2.2.2.2.1
      obtain ⟨j,hj,rfl⟩ := freeJump Q hf free
      obtain ⟨T,tp,g,z,h,_⟩ := grow R Q rp qp hj pin
      exact ⟨T,tp,g,z,by rw [h,eq]; simp⟩
  obtain ⟨T,tp,g,z,h⟩ := ext
  have both : T.contains [e,g] := ⟨x,z,h⟩
  have src : g.1 = f.1 := (T.contains_switches both).1.symm.trans link
  have mg := det T tp g (by rw [h]; simp)
  rw [src] at mg
  have same : g = f := Prod.ext src (Option.some.inj (mg.symm.trans (det Q qp f hf)))
  exact ⟨T,tp,z,same ▸ h⟩

private theorem extend (u : Word C) (R : Run S) (rp : R.permits i)
    (e : C × C) (x y : Word C) (eq : R.path = x ++ e :: y)
    (sw : Switches M.opp (e :: u))
    (each : ∀ f ∈ u, ∃ Q : Run S, Q.permits i ∧ f ∈ Q.path) :
    ∃ T : Run S, T.permits i ∧ ∃ z, T.path = x ++ (e :: u ++ z) := by
  induction u generalizing R e x y with
  | nil => exact ⟨R,rp,y,eq⟩
  | cons f u ih =>
    obtain ⟨T,tp,z,h⟩ := step det R rp eq sw.1 (each f (by simp))
    obtain ⟨U,up,r,a⟩ := ih T tp f (x ++ [e]) z (by simpa using h)
      sw.2 (fun g hg => each g (List.mem_cons_of_mem _ hg))
    exact ⟨U,up,r,by simpa using a⟩

/-- No common seed or common phase need be supplied. -/
theorem glue (ne : w ≠ []) (sw : Switches M.opp w)
    (each : ∀ e ∈ w, ∃ Q : Run S, Q.permits i ∧ e ∈ Q.path) : S.offers i w := by
  cases w with
  | nil => contradiction
  | cons e u =>
    obtain ⟨R,rp,h⟩ := each e (by simp)
    obtain ⟨x,y,eq⟩ := List.append_of_mem h
    obtain ⟨T,tp,z,hit⟩ := extend det u R rp e x y eq sw
      (fun f hf => each f (List.mem_cons_of_mem _ hf))
    exact ⟨T,tp,x,z,hit⟩

end RunGlue

theorem glueRuns {K : Type} {m i : ℕ} {A : Offers Tick} {M : Matching Tick}
    {F : Classifier Tick} {S : Opened.System ℝ Tick K m A M F}
    {mate : Tick → Option Tick} {w : Word Tick} (opp : M.opp = Overlay.flip)
    (det : ∀ Q : Run S, Q.permits i → ∀ e ∈ Q.path, mate e.1 = some e.2)
    (ne : w ≠ []) (sw : Switches Overlay.flip w)
    (each : ∀ e ∈ w, ∃ Q : Run S, Q.permits i ∧ e ∈ Q.path) :
    S.offers i w := RunGlue.glue det ne (by rw [opp]; exact sw) each

end MISR.Integration.Destination.Native
