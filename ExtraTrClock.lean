module
public import PartialSource
@[expose] public section

/-! Read the physical primitive list and its entire pending partner,
even when the latter is outside the installed list. A coincidence with
the first row then detects precisely an installed turn. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Predecessor Lax610153Proofs Lax610153.Schedules
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {i : ℕ} {S : Physical} {D : Book m i S}

/-- The converse of the stored implication, also for formal turns. -/
def BeforeTrim.Exact (d : BeforeTrim s D) : Prop :=
  ∀ u v, S.dom u → S.dom v → D.turn (S.tip true u,S.tip false v) →
    S.level 0 v = d.h (S.level 0 u)

def FullRun (S : Physical) (land : ℝ → Tick) (t : ℝ) (p : ℕ) :=
  if p ≤ S.d then forward S t p else other (land t)

theorem readFull (common : Common L r) (live : ∃ t, (L.rows j).dom t)
    (land : ℝ → Tick) (full : ∀ t, (L.rows j).dom t →
      r.P ((L.rows j).tip true t) (land t) ∧ sameCopy ((L.rows j).tip false t) (land t)) :
    ∃ h : ℝ ≃o ℝ, piecewise h ∧
      ∀ t, (L.rows j).dom t → h ((L.rows j).level 0 t) = (land t).1.2 := by
  let T := L.rows j
  let run := FullRun T land
  have first (t) : run t 0 = forward T t 0 := if_pos (Nat.zero_le _)
  have last (t) : run t (T.d+1) = other (land t) := if_neg (by omega)
  have go (t) (ht : T.dom t) : follows r.P (T.d+1) (run t) := by
    intro p hp
    have le : p ≤ T.d := Nat.le_of_lt_succ hp
    rw [show run t p = forward T t p from if_pos le]
    rcases le.lt_or_eq with lt|eq
    · rw [show run t (p+1) = forward T t (p+1) from if_pos lt,forward,forward,twice]
      exact common _ _ (L.links j t ht p lt).1
    · rw [eq,last,twice]
      exact (full t ht).1
  obtain ⟨u,hu⟩ := live
  have back (t) (ht : T.dom t) : sameCopy (run t 0) (run t (T.d+1)) := by
    rw [first,last]
    exact ⟨(full t ht).2.1,congrArg Bool.not (full t ht).2.2⟩
  obtain ⟨h,pl,read⟩ := return_extension r _ _ (go u hu) (back u hu)
  refine ⟨h,pl,?_⟩
  intro t ht
  have spell (p) (hp : p ≤ T.d+1) : sameCopy (run u p) (run t p) := by
    rcases hp.lt_or_eq with lt|eq
    · simp only [run,FullRun,if_pos (Nat.le_of_lt_succ lt)]
      exact ⟨rfl,rfl⟩
    · rw [eq]
      have a := back u hu
      have b := back t ht
      rw [first] at a b
      exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩
  have result := read _ (go t ht) spell
  rw [first,last] at result
  exact result

theorem before_of_full {D : Book m i (L.rows j)} (common : Common L r)
    (live : ∃ t, (L.rows j).dom t) (shift : Fin s)
    (full : ∀ t, (L.rows j).dom t → ∃ z,
      r.P ((L.rows j).tip true t) z ∧ sameCopy ((L.rows j).tip false t) z ∧
      ∀ v, (L.rows j).dom v → (D.turn ((L.rows j).tip true t,(L.rows j).tip false v)
        ↔ (L.rows j).tip false v = z)) :
    ∃ d : BeforeTrim s D, piecewise d.h ∧ d.Exact ∧ d.shift = shift := by
  choose! land hland using full
  obtain ⟨h,pl,read⟩ := readFull common live land
    (fun t ht => ⟨(hland t ht).1,(hland t ht).2.1⟩)
  obtain ⟨num,number⟩ := return_numbering h
  have turn (t v) (ht : (L.rows j).dom t) (hv : (L.rows j).dom v) :
      D.turn ((L.rows j).tip true t,(L.rows j).tip false v) ↔
        (L.rows j).level 0 v = h ((L.rows j).level 0 t) := by
    rw [(hland t ht).2.2 v hv,read t ht]
    have same := (hland t ht).2.1
    exact ⟨fun e => congrArg (fun z : Tick => z.1.2) e,
      fun e => Prod.ext (Prod.ext same.1 e) same.2⟩
  exact ⟨⟨h,num,shift,number,fun t v ht hv => (turn t v ht hv).mpr⟩,pl,
    fun t v ht hv => (turn t v ht hv).mp,rfl⟩

end MISR.Integration.Destination.Native.Render
