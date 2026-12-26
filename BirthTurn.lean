module
public import BirthInstalled
@[expose] public section

/-! Classify every live output cycle of the packed round. A fresh cycle
has its original physical stamps. An inherited one retains its exact
row and language, so its old book can be carried through unchanged. -/

namespace MISR.Walk.Overlay.Plan.Round
open Cyclic Marked Opened
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X]
    [Lean.Grind.Field X] [Lean.Grind.OrderedRing X] (U : Displays B)

def Born {i : Nat} {T : Strip X P X} (D : Book m i T) : Prop :=
  ∀ e, D.turn e → ∀ b, R.physicalStamp U e = some (D.system.family b,D.system.label e)

theorem birth_versions {i j : Nat} {S T : Strip X P X}
    {D : Book m i S} {G : Book m j T}
    (left : R.Born U D) (right : R.Born U G)
    {e f : Edge P X} (he : D.turn e) (hf : G.turn f)
    (same : f = e ∨ f = e.swap) (b : D.K) (c : G.K) :
    D.system.family b = G.system.family c ∧ D.system.label e = G.system.label f := by
  have agree : R.physicalStamp U f = R.physicalStamp U e := by
    rcases same with rfl|rfl
    · rfl
    · exact R.physicalStamp_swap U _
  rw [right f hf c,left e he b] at agree
  exact Prod.mk.inj (Option.some.inj agree.symm)

variable (k : Fin m) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)

include h in
theorem birth_or_old (s : Fin M) (cycle : ((out k.val).rows s).cyclic = true)
    (live : ∃ t, ((out k.val).rows s).dom t) :
    (∃ q, (out k.val).rows s = (L k.val).rows q ∧
        (out k.val).cyclicWords s = (L k.val).cyclicWords q) ∨
    ∃ D : Book m k.val ((out k.val).rows s), D.Native (out k.val) s ∧ D.F = R.flag ∧
      (∀ b, D.system.width b ≤ m) ∧ R.Born U D := by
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
      obtain ⟨D,native,turn,flag,width,stamp⟩ :=
        R.birth_cycle U a k ok out ((R.primitive_cyclic k ok).mp yes) s row words
      refine .inr ⟨D,native,flag,width,?_⟩
      intro e hit b
      rw [turn] at hit
      rw [R.physicalStamp_return U hit,stamp e b]

end MISR.Walk.Overlay.Plan.Round

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
variable {s n m i N : ℕ} {mate prev : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1}
    {J : Type} {layers : ℕ → Space N prev} {B : Plan J ℝ m layers}
    (R : Plan.Round B) (U : Plan.Round.Displays B)

/-- Turn membership follows from the physical chart and the classifier.
The argument covers reversed pieces and needs no walk permission. -/
theorem bornStamp (born : R.Born U a.book)
    {x y : Tick} (edge : piece p x y) (hot : a.book.F (x,y) = true)
    (b : a.book.K) :
    R.physicalStamp U (x,y) = some (a.book.system.family b,a.book.system.label (x,y)) := by
  rcases a.arcOfEdge edge with ⟨t,_,dom,adj⟩|⟨turn,_⟩
  · exact (Bool.false_ne_true ((a.book.cold _ ⟨t,trivial,dom,adj⟩).symm.trans hot)).elim
  · exact born _ turn b

end MISR.Integration.Destination.Native
