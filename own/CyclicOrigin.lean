module
public import CyclicBook

/-! # Recovering the source books of all live cycles after a rebuild

Each newly installed book uses exactly the old chart system, residue
order, physical classifier and turn graph of the installing round.
Inherited books remain on their original whole row lists.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
open Cyclic Marked Opened Lean.Grind
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
    (a : Label J m N) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : Complete X) (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res) (k : Fin m)
    (hk : (B.pending a.1).InternalAt a.2 k)

/-- In the primitive list both return tips are actual end copies. The
second parameter may differ from the first and need not be marked. -/
noncomputable def originBook : Book m k.val (R.primitive k a) where
  K := {b // (A.candidates c ts res).keep b}
  A := oldOffers L
  M := matchOf mate
  F := R.flag
  opposite := rfl
  system := R.system a A c ts res eq
  turn := ReturnAt B a
  fswap := R.flag_swap
  unturn := by
    rintro e ⟨t,b,p,x,y⟩
    exact ⟨t,!b,p,y,by simpa using x⟩
  ends := by
    rintro e ⟨t,r,b,x,y⟩ z hz
    let T := R.primitive k a
    let p := (a.2 k false).2
    have live := (R.primitive_dom k hk t).mpr (b false)
    have left : T.tip p t = (B.pending a.1).pair.tip false t := R.tip k (.inl a) false live
    have ready : A.ready c ts res t := by rw [Both,eq] at b; exact b
    have live' : T.dom (A.swapAddress true t) := by
      apply (R.primitive_dom k hk _).mpr
      rw [eq]
      exact (A.ready_into c ts res ready).1
    have right : T.tip (!p) (A.swapAddress true t) = (B.pending a.1).pair.tip true t :=
      A.return_tip c ts res hk ready
    have ends : ∀ s, EndIn T (fun _ => True) ((B.pending a.1).pair.tip s t) := by
      intro s
      cases s
      · exact ⟨_,_,trivial,live,left⟩
      · exact ⟨_,_,trivial,live',right⟩
    rcases hz with rfl|rfl
    · rw [← x]; exact ends _
    · rw [← y]; exact ends _
  cold := by
    rintro e ⟨t,_,live,adj⟩
    have old : (L k.val).Primitive e.1 e.2 :=
      ⟨idx k (.inl a) false,_,(R.chart k (.inl a) false).inside t live,adj⟩
    exact R.flag_old _ _ old.used
  hot := fun _ hit => R.return_flag hit
  motion := by
    intro Q permit e he
    have read := (R.realize a A c ts res eq (k:=k) Q permit).2 e he
    cases hit : R.flag e with
    | false =>
      obtain ⟨t,live,adj⟩ := (R.local_edge k a hk read.1).mpr (read.2.2 hit)
      exact .inl ⟨t,trivial,live,adj⟩
    | true =>
      exact .inr (R.permit_hit a A c ts res eq Q (w:=Q.path) ⟨[],[],by simp⟩ he hit)

variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)

/-- On the actual list, the stored permission table is exactly the book
language, in both directions and also on words without any return. -/
theorem origin_legal (u : U a = .moving A c ts res eq) (w : Word (Copy P X))
    (touch : ∀ e ∈ w, (R.primitive k a).touches e.1) :
    R.table U k a w ↔ (R.originBook a A c ts res eq k hk).legal w := by
  rw [R.table_iff U k a hk w touch,u,phase]
  constructor
  · rintro ⟨sw,edges,perm⟩
    refine ⟨sw,?_,perm⟩
    intro e he
    rcases edges e he with ⟨t,live,adj⟩|turn
    · exact .inl ⟨t,trivial,live,adj⟩
    · exact .inr turn
  · rintro ⟨sw,edges,perm⟩
    refine ⟨sw,?_,perm⟩
    intro e he
    rcases edges e he with ⟨t,_,live,adj⟩|turn
    · exact .inl ⟨t,live,adj⟩
    · exact .inr turn

include hk in
theorem native_cycle (keep : R.omitIndex a ≠ k) (s : Fin M)
    (rows : (out k.val).rows s = R.primitive k a)
    (words : (out k.val).cyclicWords s = R.table U k a) :
    ∃ D : Book m k.val ((out k.val).rows s), D.Native (out k.val) s := by
  change ∃ D : Book m k.val ((out k.val).rows s), ((out k.val).rows s).cyclic = true ∧
      ∀ w : Word (Copy P X), (∀ e ∈ w, ((out k.val).rows s).touches e.1 ∧
        ((out k.val).rows s).touches e.2) → ((out k.val).cyclicWords s w ↔ D.legal w)
  rw [rows,words]
  cases u : U a with
  | plain g => exact False.elim (g ⟨k,hk⟩)
  | moving A c ts res eq =>
    exact ⟨R.originBook a A c ts res eq k hk,(R.primitive_cyclic k hk).mpr keep,
      fun w touch => R.origin_legal a A c ts res eq k hk U u w (fun e he => (touch e he).1)⟩

include hk h in
theorem installed_native (keep : R.omitIndex a ≠ k) (live : ∃ x, (B.batch a).reserve false x) :
    ∃ s, (out k.val).rows s = R.primitive k a ∧ (out k.val).cyclicWords s = R.table U k a ∧
      ∃ D : Book m k.val ((out k.val).rows s), D.Native (out k.val) s := by
  obtain ⟨s,rows,words⟩ := R.primitive_kept _ out h k a hk live
  exact ⟨s,rows,words,R.native_cycle a k hk U out keep s rows words⟩

include h in
/-- Book availability is inductive across rebuilds. The old hypothesis
is only for inherited live cycles. Empty padding is immaterial. -/
theorem native_rebuild
    (old : ∀ i, ((L k.val).rows i).cyclic = true → (∃ t, ((L k.val).rows i).dom t) →
      ∃ D : Book m k.val ((L k.val).rows i), D.Native (L k.val) i)
    (s : Fin M) (cycle : ((out k.val).rows s).cyclic = true)
    (live : ∃ t, ((out k.val).rows s).dom t) :
    ∃ D : Book m k.val ((out k.val).rows s), D.Native (out k.val) s := by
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
    have same := ((out k.val).row_unique rs ru).1
    rw [same]
    change ∃ D : Book m k.val ((out k.val).rows u), ((out k.val).rows u).cyclic = true ∧
      ∀ w : Word (Copy P X), (∀ e ∈ w, ((out k.val).rows u).touches e.1 ∧
        ((out k.val).rows u).touches e.2) → ((out k.val).cyclicWords u w ↔ D.legal w)
    rw [eu,wu]
    exact old q cyc ⟨t,dom⟩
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
      exact R.native_cycle a k ok U out ((R.primitive_cyclic k ok).mp yes) s row words

end MISR.Walk.Overlay.Plan.Round

