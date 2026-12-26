module
public import Merge
public import Lax610153Proofs.FreshArcs
public import Lax610153Proofs.ReadArcs
public import Lax610153Proofs.EncodedDisjoint
@[expose] public section

namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Intervals (Arc ValidArc)
open Lax610153.Versions (Record)
open Lax610153.Transfer Lax610153.Schedules Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay
variable {B : Cell} {T : Source B} {m s : ℕ} {u : Record T m s}
    {e f : Arc} {X : Set Arc}

def tipEntry (e : Arc) (r : Bool) := if r then e.neg else e.pos

theorem entryMem (ok : ValidArc T e) (r : Bool) : tipEntry e r ∈ entries T.U T.P := by
  cases r
  · exact ok.hi
  · exact ok.lo

theorem entryClock (ok : ValidArc T e) (r : Bool) :
    Clock (priorReading T (tipEntry e r)) :=
  (T.timed.schedule _ (entryMem ok r).1).clocks _ (entryMem ok r).2

theorem legConvex {g : ℝ → ℝ} (c : Clock g) {D : ℝ → Prop} (cv : ConvexI D) :
    ConvexI (fun y => ∃ x, D x ∧ g x = y) := by
  rintro _ y _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ l h
  obtain ⟨t,rfl⟩ := c.bij.2 y
  refine ⟨t,?_,rfl⟩
  rcases c.mono with inc|dec
  · exact cv ha hb (inc.le_iff_le.mp l) (inc.le_iff_le.mp h)
  · exact cv hb ha (dec.le_iff_ge.mp h) (dec.le_iff_ge.mp l)

noncomputable def arcMap (u : Record T m s) (ok : ValidArc T e) :
    PairMap ℝ (Set Cell) ℝ where
  dom := fun x => x ∈ e.span
  convex := by
    obtain ⟨a,b,_,h⟩ := ok.closed
    rw [h]
    exact fun _ _ _ l r x y => ⟨l.1.trans x,y.trans r.2⟩
  panel := fun r => (tipEntry e r).1
  port := fun r => u.R.index (tipEntry e r)
  level := fun r => priorReading T (tipEntry e r)
  order := by
    intro r
    rcases (entryClock ok r).mono with inc|dec
    · exact .inl (fun _ _ _ _ h => inc.monotone h)
    · exact .inr (fun _ _ _ _ h => dec.antitone h)
  inject := fun r _ _ _ _ eq => (entryClock ok r).bij.1 eq

theorem arcMap_full (u : Record T m s) (ok : ValidArc T e) (r : Bool) :
    ConvexI (fun y => ∃ x, (arcMap u ok).dom x ∧ (arcMap u ok).level r x = y) :=
  legConvex (entryClock ok r) (arcMap u ok).convex

theorem arcMap_unique (u : Record T m s)
    (ok : ∀ e ∈ X, ValidArc T e)
    (apart : ∀ e ∈ X, ∀ f ∈ X, e.pos.2 = f.pos.2 → e ≠ f → Disjoint e.span f.span)
    (he : e ∈ X) (hf : f ∈ X)
    {i j : Bool} {x y : ℝ} (hx : x ∈ e.span) (hy : y ∈ f.span)
    (eq : (arcMap u (ok e he)).tip i x = (arcMap u (ok f hf)).tip j y) :
    e = f ∧ i = j ∧ x = y := by
  obtain ⟨idx,t⟩ := read_unique (x:=x) (t:=y) u.range
    (entryMem (ok e he) i) (entryMem (ok f hf) j) eq
  subst y
  have pol (a : Arc) (h : a ∈ X) (r : Bool) :
      (physical (tipEntry a r)).2 = !r := by
    cases r
    · exact (ok a h).high
    · exact (ok a h).low
  have side : i = j := by
    have h := pol e he i
    rw [idx,pol f hf j] at h
    simpa using h.symm
  have rod (a : Arc) (h : a ∈ X) (r : Bool) :
      a.pos.2 = (tipEntry a r).2 := by
    cases r
    · rfl
    · exact (ok a h).axis
  have same := (rod e he i).trans ((congrArg Prod.snd idx).trans (rod f hf j).symm)
  refine ⟨?_,side,rfl⟩
  by_contra ne
  exact Set.disjoint_left.mp (apart e he f hf same ne) hx hy

end MISR.Integration.Destination
