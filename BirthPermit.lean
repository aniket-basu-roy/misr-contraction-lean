module
public import MakeMount
@[expose] public section

/-! Read any uncut marked moving pair on the grid that installed it.
The two orientations can use a single orbit and opposite traversal flags. -/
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

theorem marked_alignment (mem : t ∈ ts) (both : Both (B:=B) a t.val)
    (moves : (B.pending a.1).coordinate j false t.val t.property ≠
      (B.pending a.1).coordinate j true t.val t.property)
    (uncut : ¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
      ((B.pending a.1).coordinate j true t.val t.property)) :
    let H := B.pending a.1
    let S := R.system a A c ts res eq
    ∃ (b : {b // (A.candidates c ts res).keep b}) (d : ℕ) (x : ℝ) (r : Bool),
      d+1 < S.width b ∧ (S.grid b).Own d x ∧
      H.pair.tip r t.val = S.pin b true x ∧
      H.pair.tip (!r) t.val = S.pin b false ((S.grid b).f x) := by
  intro H S
  let C := A.candidates c ts res
  let u := fun r => H.coordinate j r t.val t.property
  have left : A.U c ts res (u false) := by
    have h := both false
    rw [eq] at h
    exact (A.batch_reserve c ts res false t.property).mp h
  have joint := (A.joint_iff c ts res mem).mpr ⟨.inl left,uncut⟩
  obtain ⟨b,kept,hx,hy⟩ := joint
  cases b with
  | inr g =>
    exact False.elim (moves ((A.ordinary_actual c ts res mem).1.mpr
      (.inl ((A.layout c ts res).free (g:=g) hx))))
  | inl b =>
    let w : {b // C.keep b} := ⟨b,kept⟩
    let r := !(C.start b)
    have carrier (v : Bool) : C.carrier b (u v) := by
      cases v
      · exact hx
      · exact hy
    obtain ⟨d,hd,dx⟩ := carrier r
    obtain ⟨e,he,ey⟩ := carrier (!r)
    have pin (v : Bool) : H.pair.tip (legAt (C.start b) v) t.val =
        S.pin w v (u (legAt (C.start b) v)) := by
      let l := legAt (C.start b) v
      change H.pair.tip l t.val = H.pair.tip l (A.conflict.addr l (u l))
      exact congrArg (H.pair.tip l) (A.conflict.addr_of_coordinate l t.property).symm
    have p : H.pair.tip r t.val = S.pin w true (u r) := pin true
    have q : H.pair.tip (!r) t.val = S.pin w false (u (!r)) := by
      rw [show (!r) = C.start b from Bool.not_not _]
      exact pin false
    have move : (S.grid w).f (u r) = u (!r) :=
      R.stepLink a A c ts res eq w d e (u r) (u (!r)) hd he dx ey
        ⟨t.val,r,both,p,q⟩
    have next := ((S.grid w).own_step d (u r)).mpr dx
    rw [move] at next
    have de := (S.grid w).owner_unique next ey
    exact ⟨w,d,u r,r,de.symm ▸ he,dx,p,by rw [move]; exact q⟩

variable (k : Fin m) (hk : (B.pending a.1).InternalAt a.2 k)

include hk in
theorem marked_run (mem : t ∈ ts) (both : Both (B:=B) a t.val)
    (moves : (B.pending a.1).coordinate j false t.val t.property ≠
      (B.pending a.1).coordinate j true t.val t.property)
    (uncut : ¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
      ((B.pending a.1).coordinate j true t.val t.property)) (v : Bool) :
    let H := B.pending a.1
    let S := R.system a A c ts res eq
    ∃ Q : Run S, Q.n = 1 ∧ Q.jump 0 = (H.pair.tip v t.val,H.pair.tip (!v) t.val) := by
  intro H S
  obtain ⟨b,d,x,r,stop,own,p,q⟩ := R.marked_alignment a A c ts res eq mem both moves uncut
  obtain ⟨u,seed,hit⟩ := (R.makeMount a A c ts res eq k hk).seeds b x d own
  change (S.grid b).orbit u d = x at hit
  have last : (S.grid b).orbit u (d+1) = (S.grid b).f x := by rw [Grid.orbit,hit]
  let run := fun rev => (⟨b,u,seed,d,d+1,by omega,stop,rev⟩ : Run S)
  have one (rev : Bool) : (run rev).n = 1 := by change d+1-d=1; omega
  by_cases same : v = r
  · rw [same,p,q]
    refine ⟨run false,one _,?_⟩
    simp only [Run.jump,Run.entry,Run.exit,Run.point,Run.cell,run,Bool.false_eq_true,
      ite_false,Nat.add_zero,hit,last]
    rfl
  · have rev : v = (!r) := by cases r <;> cases v <;> simp_all
    rw [rev,Bool.not_not,q,p]
    refine ⟨run true,one _,?_⟩
    simp only [Run.jump,Run.entry,Run.exit,Run.point,Run.cell,run,ite_true,Nat.sub_zero,
      Nat.add_sub_cancel,hit,last]
    rfl

end MISR.Walk.Overlay.Plan.Round
