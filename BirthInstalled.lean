module
public import CutExact
public import CutIdentity
public import CyclicBridge
@[expose] public section

/-! The stamp of a physical return is fixed by the actual installing
round and its displays. It does not depend on the version of the output,
the traversal direction, or whether the jump lies in a permitted run. -/

namespace MISR.Walk.Overlay.Plan.Round
open Cyclic Marked Opened Lean.Grind
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X] [Lean.Grind.Field X] [Lean.Grind.OrderedRing X]

noncomputable def birthNumber {a : Label J m N} : Display B a → Edge P X → Nat
  | .plain _ => fun _ => 0
  | .moving A c ts res eq => (R.system a A c ts res eq).label

variable (U : Displays B)

noncomputable def birthStamp (a : Label J m N) (e : Edge P X) : Versions m × Nat :=
  (winners B a,R.birthNumber (U a) e)

theorem birth_swap (a : Label J m N) (e : Edge P X) :
    R.birthStamp U a e.swap = R.birthStamp U a e := by
  unfold birthStamp
  cases U a with
  | plain _ => rfl
  | moving A c ts res eq =>
    exact Prod.ext rfl (max_comm ((R.system a A c ts res eq).owner e.2)
      ((R.system a A c ts res eq).owner e.1))

omit [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X] [Lean.Grind.Field X] [Lean.Grind.OrderedRing X] in
theorem birth_reverse {a : Label J m N} {e : Edge P X}
    (ha : ReturnAt B a e) : ReturnAt B a e.swap := by
  obtain ⟨t,r,both,x,y⟩ := ha
  exact ⟨t,!r,both,y,by simpa using x⟩

theorem birth_agree {a b : Label J m N} {e f : Edge P X}
    (ha : ReturnAt B a e) (hb : ReturnAt B b f) (same : f = e ∨ f = e.swap) :
    R.birthStamp U a e = R.birthStamp U b f := by
  rcases same with rfl|rfl
  · rw [ha.owner.unique hb.owner]
  · rw [(birth_reverse ha).owner.unique hb.owner, R.birth_swap]

/-- A function of physical copies alone. -/
noncomputable def physicalStamp (e : Edge P X) : Option (Versions m × Nat) := by
  classical
  exact if h : ∃ a, ReturnAt B a e then some (R.birthStamp U h.choose e) else none

theorem physicalStamp_return {a : Label J m N} {e : Edge P X} (h : ReturnAt B a e) :
    R.physicalStamp U e = some (R.birthStamp U a e) := by
  have ex : ∃ a, ReturnAt B a e := ⟨a,h⟩
  rw [physicalStamp,dif_pos ex]
  exact congrArg some (R.birth_agree U ex.choose_spec h (.inl rfl))

theorem physicalStamp_swap (e : Edge P X) :
    R.physicalStamp U e.swap = R.physicalStamp U e := by
  by_cases h : ∃ a, ReturnAt B a e
  · obtain ⟨a,h⟩ := h
    rw [R.physicalStamp_return U (birth_reverse h),R.physicalStamp_return U h,R.birth_swap]
  · have g : ¬∃ a, ReturnAt B a e.swap := by
      rintro ⟨a,hit⟩
      exact h ⟨a,birth_reverse hit⟩
    rw [physicalStamp,physicalStamp,dif_neg h,dif_neg g]

variable (a : Label J m N) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : Complete X) (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res)

/-- Read a birth directly from the native orbit, with half-open ownership
at either end. No permission hypothesis on the run is needed. -/
theorem birth_run (u : U a = .moving A c ts res eq)
    (Q : Opened.Run (R.system a A c ts res eq))
    {e : Edge P X} (mem : e ∈ Q.path) (hot : R.flag e = true) :
    let S := R.system a A c ts res eq
    ReturnAt B a e ∧ R.birthStamp U a e = (S.family Q.b,S.label e) ∧
    ∃ i, i < Q.n ∧ e = Q.jump i ∧
      S.label e = max (Q.cell i) (Q.cell (i+1)) ∧
      (∀ t, Q.point i = (S.grid Q.b).z t → Q.cell i = t) ∧
      (∀ t, Q.point (i+1) = (S.grid Q.b).z t → Q.cell (i+1) = t) := by
  intro S
  have ret : ReturnAt B a e :=
    R.permit_hit a A c ts res eq Q (w:=Q.path) ⟨[],[],by simp⟩ mem hot
  obtain ⟨i,hi,rfl⟩ := Q.singleJump mem hot
  refine ⟨ret, ?_, i,hi,rfl,Q.jump_label i hi,?_,?_⟩
  · unfold birthStamp
    rw [u]
    rfl
  · intro t land
    exact (S.grid Q.b).owner_unique (Q.owned i) (by rw [land]; exact (S.grid Q.b).endpoint _)
  · intro t land
    exact (S.grid Q.b).owner_unique (Q.owned (i+1)) (by rw [land]; exact (S.grid Q.b).endpoint _)

variable (k : Fin m) (hk : (B.pending a.1).InternalAt a.2 k)
    {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)

include hk in
theorem birth_cycle (keep : R.omitIndex a ≠ k) (s : Fin M)
    (rows : (out k.val).rows s = R.primitive k a)
    (words : (out k.val).cyclicWords s = R.table U k a) :
    ∃ D : Book m k.val ((out k.val).rows s),
      D.Native (out k.val) s ∧ D.turn = ReturnAt B a ∧ D.F = R.flag ∧ (∀ b, D.system.width b ≤ m) ∧
      ∀ e b, R.birthStamp U a e = (D.system.family b, D.system.label e) := by
  change ∃ D : Book m k.val ((out k.val).rows s),
      (((out k.val).rows s).cyclic = true ∧
      ∀ w : Word (Copy P X), (∀ e ∈ w, ((out k.val).rows s).touches e.1 ∧
        ((out k.val).rows s).touches e.2) → ((out k.val).cyclicWords s w ↔ D.legal w)) ∧
      D.turn = ReturnAt B a ∧ D.F = R.flag ∧ (∀ b, D.system.width b ≤ m) ∧ ∀ e b, R.birthStamp U a e = (D.system.family b, D.system.label e)
  rw [rows,words]
  cases u : U a with
  | plain g => exact False.elim (g ⟨k,hk⟩)
  | moving A c ts res eq =>
    refine ⟨R.originBook a A c ts res eq k hk,⟨(R.primitive_cyclic k hk).mpr keep,
      fun w touch => R.origin_legal a A c ts res eq k hk U u w (fun e he => (touch e he).1)⟩,rfl,rfl,fun b => A.size c ts res b.val,?_⟩
    intro e b
    unfold birthStamp
    rw [u]
    rfl

include hk h in
theorem birth_installed (keep : R.omitIndex a ≠ k) (live : ∃ x, (B.batch a).reserve false x) :
    ∃ s : Fin M, (out k.val).rows s = R.primitive k a ∧
      (out k.val).cyclicWords s = R.table U k a ∧
      ∃ D : Book m k.val ((out k.val).rows s),
        D.Native (out k.val) s ∧ D.turn = ReturnAt B a ∧ D.F = R.flag ∧ (∀ b, D.system.width b ≤ m) ∧
        ∀ e, D.turn e → ∀ b, R.physicalStamp U e = some (D.system.family b, D.system.label e) := by
  obtain ⟨s,rows,words⟩ := R.primitive_kept _ out h k a hk live
  obtain ⟨D,native,turn,flag,width,stamp⟩ := R.birth_cycle U a k hk out keep s rows words
  refine ⟨s,rows,words,D,native,turn,flag,width,?_⟩
  intro e he b
  rw [turn] at he
  rw [R.physicalStamp_return U he,stamp e b]

end MISR.Walk.Overlay.Plan.Round
