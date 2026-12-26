module
public import ExtraTrCarve
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Predecessor Lax610153Proofs Lax610153.Schedules
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round
open scoped Classical

variable {B : Cell} {A : Source B} {m s n l : ℕ} {J : Type}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {i : ℕ} {S : Physical} {D : Book m i S}
    {old : Tick → Option Tick} {G : ℕ → Space l old} {P : Plan J ℝ m G}
    {a : Label J m l} {k : Fin m}

/-- Every native turn is between opposite slots, including its reversal.
This supplies the orientation hypothesis of Exact.carve_loss directly at birth. -/
theorem HasEnds.orient (ends : HasEnds P a S) (graph : D.turn = ReturnAt P a)
    {e : Tick × Tick} (turn : D.turn e) :
    ∃ x y, S.dom x ∧ S.dom y ∧
      (e = (S.tip true x,S.tip false y) ∨ e = (S.tip false y,S.tip true x)) := by
  obtain ⟨q,ends⟩ := ends
  have slot (z : Tick) (hz : z = e.1 ∨ z = e.2) (b : Bool) (x : ℝ)
      (hx : (P.batch a).reserve b x) (eq : (P.pending a.1).pair.tip b x = z) :
      ∃ t, S.dom t ∧
      ((b = q ∧ S.tip true t = z) ∨ (b = !q ∧ S.tip false t = z)) := by
    obtain ⟨t,r,_,ht,et⟩ := D.ends e turn z hz
    refine ⟨t,ht,?_⟩
    have cx := ((P.batch a).closed b x hx).1
    cases r with
    | true =>
      obtain ⟨y,hy,ey⟩ := (ends t ht).1
      have cy := ((P.batch a).closed q y hy).1
      exact .inl ⟨(P.identify (a:=a) (b:=a) cx cy
        (eq.trans (et.symm.trans ey))).2.1,et⟩
    | false =>
      obtain ⟨y,hy,ey⟩ := (ends t ht).2
      have cy := ((P.batch a).closed (!q) y hy).1
      exact .inr ⟨(P.identify (a:=a) (b:=a) cx cy
        (eq.trans (et.symm.trans ey))).2.1,et⟩
  rw [graph] at turn
  obtain ⟨x,b,both,ex,ey⟩ := turn
  obtain ⟨u,hu,left⟩ := slot _ (.inl rfl) _ _ (both b) ex
  obtain ⟨v,hv,right⟩ := slot _ (.inr rfl) _ _ (both (!b)) ey
  rcases left with ⟨bu,eu⟩|⟨bu,eu⟩ <;> rcases right with ⟨bv,ev⟩|⟨bv,ev⟩
  · rw [bu] at bv
    cases q <;> contradiction
  · exact ⟨u,v,hu,hv,.inl (Prod.ext eu.symm ev.symm)⟩
  · exact ⟨v,u,hv,hu,.inr (Prod.ext eu.symm ev.symm)⟩
  · rw [bu] at bv
    cases q <;> contradiction

end MISR.Integration.Destination.Native.Render
