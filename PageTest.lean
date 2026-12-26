module
public import StampMixed
@[expose] public section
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


structure Reading {T : MISR.Integration.Destination.Native.Physical}
    (U : Displays B) (D : Book m k.val T) where
  index : Fin m
  atlas : Charts (B.pending a.1) a.2 index
  order : MISR.Walk.Marked.Complete ℝ
  marks : List {t // (B.pending a.1).cell a.2 t}
  res : Fin m
  batch : B.batch a = atlas.batch order marks res
  display : U a = .moving atlas order marks res batch
  test : R.MarkedTest a atlas order marks res k U D

variable (U : Displays B) {M : Nat} (out : Nat → Space M R.next)
    (h : R.Packed (R.table U) out)

include hk in
theorem mounted_test (keep : R.omitIndex a ≠ k) (s : Fin M)
    (rows : (out k.val).rows s = R.primitive k a)
    (words : (out k.val).cyclicWords s = R.table U k a) :
    ∃ D : Book m k.val ((out k.val).rows s),
      D.Native (out k.val) s ∧ D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧
      R.Born U D ∧ Nonempty (Mount D) ∧ Nonempty (R.Reading a k U D) := by
  change ∃ D : Book m k.val ((out k.val).rows s),
      (((out k.val).rows s).cyclic = true ∧
      ∀ w : Word Tick, (∀ e ∈ w, ((out k.val).rows s).touches e.1 ∧
        ((out k.val).rows s).touches e.2) → ((out k.val).cyclicWords s w ↔ D.legal w)) ∧
      D.turn = ReturnAt B a ∧ D.F = R.flag ∧ Narrow D ∧ R.Born U D ∧ Nonempty (Mount D) ∧ Nonempty (R.Reading a k U D)
  rw [rows,words]
  cases u : U a with
  | plain g => exact False.elim (g ⟨k,hk⟩)
  | moving A c ts res eq =>
    refine ⟨R.originBook a A c ts res eq k hk,⟨(R.primitive_cyclic k hk).mpr keep,
      fun w touch => R.origin_legal a A c ts res eq k hk U u w (fun e he => (touch e he).1)⟩,
      rfl,rfl,born_narrow R a A c ts res eq k hk,?_,⟨R.makeMount a A c ts res eq k hk⟩,⟨_,A,c,ts,res,eq,u,?_⟩⟩
    · intro e he b
      change ReturnAt B a e at he
      rw [R.physicalStamp_return U he,birthStamp,u]
      rfl

    · intro t mem both moves uncut v
      exact R.marked_birth_iff a A c ts res eq k hk U u keep mem both moves uncut v

end MISR.Walk.Overlay.Plan.Round
