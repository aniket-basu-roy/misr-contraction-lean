module
public import BirthPermitTest
@[expose] public section

/-! One mounted book handles all marked returns on the packed output. -/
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

variable (k : Fin m) (U : Displays B)

def MarkedTest {T : MISR.Integration.Destination.Native.Physical} (D : Book m k.val T) : Prop :=
  ∀ (t : {t // (B.pending a.1).cell a.2 t}), t ∈ ts → Both (B:=B) a t.val →
    (B.pending a.1).coordinate j false t.val t.property ≠
      (B.pending a.1).coordinate j true t.val t.property →
    (¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
      ((B.pending a.1).coordinate j true t.val t.property)) → ∀ v : Bool,
    let H := B.pending a.1
    let e := (H.pair.tip v t.val,H.pair.tip (!v) t.val)
    let w := R.birthStamp U a e
    R.physicalStamp U e = some w ∧ 0 < w.1.size ∧
    (Authorized D e ↔ w.1.atIdx (w.2 % w.1.size) ≠ k.val)

theorem packed_authorization (disp : U a = .moving A c ts res eq)
    {M : ℕ} (out : ℕ → Space M R.next) (h : R.Packed (R.table U) out)
    (hk : (B.pending a.1).InternalAt a.2 k) (keep : R.omitIndex a ≠ k)
    (live : ∃ x, (B.batch a).reserve false x) :
    ∃ s : Fin M, (out k.val).rows s = R.primitive k a ∧
      (out k.val).cyclicWords s = R.table U k a ∧
      ∃ D : Book m k.val ((out k.val).rows s),
        D.Native (out k.val) s ∧ D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧
        R.Born U D ∧ Nonempty (Mount D) ∧ R.MarkedTest a A c ts res k U D := by
  obtain ⟨s,rows,words⟩ := R.primitive_kept _ out h k a hk live
  refine ⟨s,rows,words,?_⟩
  change ∃ D : Book m k.val ((out k.val).rows s),
      (((out k.val).rows s).cyclic = true ∧
      ∀ w : Word Tick, (∀ e ∈ w, ((out k.val).rows s).touches e.1 ∧
        ((out k.val).rows s).touches e.2) → ((out k.val).cyclicWords s w ↔ D.legal w)) ∧
      D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧ R.Born U D ∧
        Nonempty (Mount D) ∧ R.MarkedTest a A c ts res k U D
  rw [rows,words]
  refine ⟨R.originBook a A c ts res eq k hk,⟨(R.primitive_cyclic k hk).mpr keep,
    fun w touch => R.origin_legal a A c ts res eq k hk U disp w (fun e he => (touch e he).1)⟩,
    rfl,rfl,born_narrow R a A c ts res eq k hk,?_,⟨R.makeMount a A c ts res eq k hk⟩,?_⟩
  · intro e he b
    change ReturnAt B a e at he
    rw [R.physicalStamp_return U he,birthStamp,disp]
    rfl
  · intro t mem both moves uncut v
    exact R.marked_birth_iff a A c ts res eq k hk U disp keep mem both moves uncut v

end MISR.Walk.Overlay.Plan.Round
