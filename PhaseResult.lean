module
public import ClipPhase
public import ZoneShrink
public import PhaseSource
@[expose] public section

/-! Preservation and lifting with the physical residue, starting from the packed operation. -/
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

open Lax610153.CyclicStrip Lax610153.CycleDivision
theorem packed_phases (disp : U a = .moving A c ts res eq)
    {M : ℕ} (out : ℕ → Space M R.next) (h : R.Packed (R.table U) out)
    (hk : (B.pending a.1).InternalAt a.2 k) (keep : R.omitIndex a ≠ k)
    (live : ∃ x, (B.batch a).reserve false x) :
    ∃ slot : Fin M, (out k.val).rows slot = R.primitive k a ∧
      (out k.val).cyclicWords slot = R.table U k a ∧
      ∀ {s : ℕ} (p : Slice s) (chart : RowChart m k.val (out k.val) p.1),
        chart.slot = slot → Moving p → Regular p.1 → wholePart p.1 p.2 →
        ∃ T : Fin s → Set ℝ, Partition p T ∧
          {W | (∃ j, T j = W) ∧ W.Nonempty}.ncard ≤ s ∧
          (∀ w : Word Tick, Switches flip w → (∀ e ∈ w, kept p T e.1 e.2) →
            (out k.val).offer w) ∧
          ∀ (t : {t // (B.pending a.1).cell a.2 t}), t ∈ ts → Both (B:=B) a t.val →
            (B.pending a.1).coordinate j false t.val t.property ≠
              (B.pending a.1).coordinate j true t.val t.property →
            (¬ A.Cut c ts res ((B.pending a.1).coordinate j false t.val t.property)
              ((B.pending a.1).coordinate j true t.val t.property)) → ∀ v : Bool,
            let H := B.pending a.1
            let e := (H.pair.tip v t.val,H.pair.tip (!v) t.val)
            let w := R.birthStamp U a e
            R.physicalStamp U e = some w ∧ 0 < w.1.size ∧
            (piece p e.1 e.2 → w.1.atIdx (w.2 % w.1.size) ≠ k.val → kept p T e.1 e.2) := by
  obtain ⟨slot,row,cyc,D,native,_,_,_,_,⟨mt⟩,test⟩ :=
    R.packed_authorization a A c ts res eq k U disp out h hk keep live
  refine ⟨slot,row,cyc,?_⟩
  intro s p chart he mv reg whole
  subst slot
  let b := MISR.Integration.Destination.Native.rebook chart D native
  obtain ⟨T,partn,_,count,save,lift⟩ :=
    moving_phases (a:=b) (p:=p) mt mv reg whole
  refine ⟨T,partn,count,lift,?_⟩
  intro t mem both diff cut v
  obtain ⟨stamp,pos,iff⟩ := test t mem both diff cut v
  exact ⟨stamp,pos,fun e ne => save _ _ e (.inr (iff.mpr ne))⟩

end MISR.Walk.Overlay.Plan.Round
