module
public import ResGuard
public import RealRound
@[expose] public section

/-! Trace every live cyclic slot through the actual address list.
The address proof adapts the case split of CyclicOrigin.native_rebuild. -/
namespace MISR.Walk.Overlay.Plan.Round
open MISR.Integration MISR.Integration.Destination MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.CyclicStrip Cyclic Marked

variable {J : Type} {M N : ℕ} {mate : Tick → Option Tick} {L : ℕ → Space N mate}
    {B : Plan J ℝ M L} (R : Round B) (U : Displays B)
    {z : ℕ} (out : ℕ → Space z R.next) (h : R.Packed (R.table U) out)

include h in
theorem loop_source (k : Fin M) (s : Fin z) (cycle : ((out k.val).rows s).cyclic = true)
    (live : ∃ t, ((out k.val).rows s).dom t) :
    (∃ i, ((L k.val).rows i).cyclic = true ∧ (∃ t, ((L k.val).rows i).dom t) ∧
      (out k.val).rows s = (L k.val).rows i ∧
      (out k.val).cyclicWords s = (L k.val).cyclicWords i) ∨
    ∃ a : Label J M N, (B.pending a.1).InternalAt a.2 k ∧ R.omitIndex a ≠ k ∧
      (out k.val).rows s = R.primitive k a ∧ (out k.val).cyclicWords s = R.table U k a := by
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
    exact .inl ⟨q,cyc,⟨t,dom⟩,eu,wu⟩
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
      exact .inr ⟨a,ok,(R.primitive_cyclic k ok).mp yes,row,words⟩

include h in
theorem slot_preserved {b : ℕ} {v : Fin M} {C : Cycle (s b)}
    (c : Reseal.Chart (m b) v.val C) (page : Reseal.FullSlot c (L v.val)) :
    Reseal.FullSlot c (out v.val) := by
  obtain ⟨j,cyc,dom,len,touch,words⟩ := page
  obtain ⟨i,r,p⟩ := R.cycle_unchanged _ out h v j cyc dom
  refine ⟨i,by rw [r]; exact cyc,?_,?_,?_,p.trans words⟩
  · rw [r]; exact dom
  · rw [r]; exact len
  · intro x
    change ((out v.val).rows i).touches x ↔ _
    rw [r]
    exact touch x

end MISR.Walk.Overlay.Plan.Round
