module
public import StepLink
public import Mounted
@[expose] public section

/-! The native chart data are present in each freshly installed cycle.
Rebuilds which carry a whole cyclic list preserve these data as well. -/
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
    (k : Fin m) (hk : (B.pending a.1).InternalAt a.2 k)

noncomputable def makeMount : Mount (R.originBook a A c ts res eq k hk) where
  addr _ := A.conflict.addr false
  side b := legAt (a.2 k false).2 ((R.openedBlocks a A c ts res eq).start b)
  paired := R.next
  deterministic := by
    intro Q ok e he
    cases fl : R.flag e with
    | false => exact R.old (((R.realize a A c ts res eq (k:=k) Q ok).2 e he).2.2 fl).1.used
    | true => exact R.added ((R.flag_iff _ _).mp fl)
  seeds := by
    intro b x d h
    have onto : ∀ y, ∃ z, b.val.grid.f z = y := by
      intro y
      let T := A.line c
      let r := b.val.part.dir
      refine ⟨T.map (!r) y,?_⟩
      change T.map r (T.map (!r) y) = y
      simpa only [Bool.not_not] using T.inv (!r) y
    exact b.val.grid.seed_exists onto h
  realize := by
    intro Q ok i hi
    have g := R.realize_part a A c ts res eq (k:=k) Q ok i hi
    dsimp only at g ⊢
    have leg (p q r : Bool) : legAt (legAt p q) r = legAt p (legAt q r) := by
      cases p <;> cases q <;> cases r <;> rfl
    rw [leg]
    exact g
  between := R.addrBetween a A c ts res eq
  link := R.stepLink a A c ts res eq

variable (U : Displays B) {M : Nat} (out : Nat → Space M R.next)
    (h : R.Packed (R.table U) out)

include hk in
theorem mounted_cycle (keep : R.omitIndex a ≠ k) (s : Fin M)
    (rows : (out k.val).rows s = R.primitive k a)
    (words : (out k.val).cyclicWords s = R.table U k a) :
    ∃ D : Book m k.val ((out k.val).rows s),
      D.Native (out k.val) s ∧ D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧
      R.Born U D ∧ Nonempty (Mount D) := by
  change ∃ D : Book m k.val ((out k.val).rows s),
      (((out k.val).rows s).cyclic = true ∧
      ∀ w : Word Tick, (∀ e ∈ w, ((out k.val).rows s).touches e.1 ∧
        ((out k.val).rows s).touches e.2) → ((out k.val).cyclicWords s w ↔ D.legal w)) ∧
      D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧ R.Born U D ∧ Nonempty (Mount D)
  rw [rows,words]
  cases u : U a with
  | plain g => exact False.elim (g ⟨k,hk⟩)
  | moving A c ts res eq =>
    refine ⟨R.originBook a A c ts res eq k hk,⟨(R.primitive_cyclic k hk).mpr keep,
      fun w touch => R.origin_legal a A c ts res eq k hk U u w (fun e he => (touch e he).1)⟩,
      rfl,rfl,born_narrow R a A c ts res eq k hk,?_,⟨R.makeMount a A c ts res eq k hk⟩⟩
    intro e he b
    change ReturnAt B a e at he
    rw [R.physicalStamp_return U he,birthStamp,u]
    rfl

include hk h in
theorem mounted_installed (keep : R.omitIndex a ≠ k)
    (live : ∃ x, (B.batch a).reserve false x) :
    ∃ s : Fin M, (out k.val).rows s = R.primitive k a ∧
      (out k.val).cyclicWords s = R.table U k a ∧
      ∃ D : Book m k.val ((out k.val).rows s),
        D.Native (out k.val) s ∧ D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧
        R.Born U D ∧ Nonempty (Mount D) := by
  obtain ⟨s,rows,words⟩ := R.primitive_kept _ out h k a hk live
  exact ⟨s,rows,words,R.mounted_cycle a k hk U out keep s rows words⟩

include h in
theorem mounted_or_old (s : Fin M) (cycle : ((out k.val).rows s).cyclic = true)
    (live : ∃ t, ((out k.val).rows s).dom t) :
    (∃ q, (out k.val).rows s = (L k.val).rows q ∧
        (out k.val).cyclicWords s = (L k.val).cyclicWords q) ∨
    ∃ D : Book m k.val ((out k.val).rows s), D.Native (out k.val) s ∧ D.F = R.flag ∧
      Narrow D ∧ R.Born U D ∧ Nonempty (Mount D) := by
  obtain ⟨i,rows,words⟩ := (h k).2.2.2.2 s live
  let W := R.table U
  let b := (R.addresses k).get i
  change (out k.val).rows s = (R.emit k W b).parts.strip at rows
  change (out k.val).cyclicWords s = (R.emit k W b).words at words
  rw [rows] at cycle
  generalize b = b' at rows words cycle
  cases b' with
  | inr gap =>
    let q := gap.val.idx
    have cyc : ((L k.val).rows q).cyclic = true := cycle
    obtain ⟨t,dt⟩ := gap.val.live
    have dom : ((L k.val).rows q).dom t := (R.uncut k gap).inside t dt
    obtain ⟨u,eu,wu⟩ := R.cycle_unchanged _ out h k q cyc ⟨t,dom⟩
    let v := (((L k.val).rows q).entry t 0).1
    have rs : (out k.val).rowAt s 0 t v := by
      unfold Layer.rowAt
      rw [rows]
      exact ⟨Nat.zero_le _,dt,rfl⟩
    have ru : (out k.val).rowAt u 0 t v := by
      unfold Layer.rowAt
      rw [eu]
      exact ⟨Nat.zero_le _,dom,rfl⟩
    rw [((out k.val).row_unique rs ru).1]
    exact .inl ⟨q,eu,wu⟩
  | inl job =>
    cases job with
    | inr q =>
      have g : (R.op k W (.inr q)).parts.strip.cyclic = false :=
        (R.op k W (.inr q)).parts.flag
      exact False.elim (Bool.false_ne_true (g.symm.trans cycle))
    | inl a =>
      have yes : R.cyclic k (.inl a) = true :=
        (R.op k W (.inl a)).parts.flag.symm.trans cycle
      have single : two (B:=B) k (.inl a) ≠ true := by
        intro bad
        rw [R.double_path k _ bad] at yes
        contradiction
      have ok : (B.pending a.1).InternalAt a.2 k :=
        Classical.byContradiction fun no => single ((double_iff k a).mpr no)
      have row : (out k.val).rows s = R.primitive k a :=
        rows.trans (Parts.build_single (L k.val) _ _ _ _ _ (R.chart k (.inl a))
          (R.region_convex k (.inl a)) (endSlot k (.inl a)) (fun r => R.links k _)
          (R.bridge k (.inl a)) (R.double_path k (.inl a)) single)
      obtain ⟨D,native,_,flag,width,born,mt⟩ :=
        R.mounted_cycle a k ok U out ((R.primitive_cyclic k ok).mp yes) s row words
      exact .inr ⟨D,native,flag,width,born,mt⟩

include h in
theorem mounted_rebuild
    (old : ∀ i, ((L k.val).rows i).cyclic = true → (∃ t, ((L k.val).rows i).dom t) →
      ∃ D : Book m k.val ((L k.val).rows i), D.Native (L k.val) i ∧ Narrow D ∧ Nonempty (Mount D))
    (s : Fin M) (cycle : ((out k.val).rows s).cyclic = true)
    (live : ∃ t, ((out k.val).rows s).dom t) :
    ∃ D : Book m k.val ((out k.val).rows s), D.Native (out k.val) s ∧
      Narrow D ∧ Nonempty (Mount D) := by
  rcases R.mounted_or_old k U out h s cycle live with ⟨i,row,words⟩|⟨D,native,_,width,_,mt⟩
  · rw [row] at cycle live
    change ∃ D : Book m k.val ((out k.val).rows s),
      (((out k.val).rows s).cyclic = true ∧
      ∀ w : Word Tick, (∀ e ∈ w, ((out k.val).rows s).touches e.1 ∧
        ((out k.val).rows s).touches e.2) → ((out k.val).cyclicWords s w ↔ D.legal w)) ∧
      Narrow D ∧ Nonempty (Mount D)
    rw [row,words]
    exact old i cycle live
  · exact ⟨D,native,width,mt⟩

end MISR.Walk.Overlay.Plan.Round
