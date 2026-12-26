module
public import RealPLNormalize
@[expose] public section

/-! Use the actual spine coordinate for every fresh pair. Matching the
graph alone would allow a nonlinear change in its parameter. -/
namespace MISR.Integration.RealPL
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Bands Lax610153.Orientation Lax610153.Schedules
open Lax610153.Versions Lax610153.Transfer Lax610153Proofs
open Lax610153.Update Lax610153.Subdivision Lax610153.Refinement Lax610153.Spines Lax610153.Combs
open Lax610153.Intervals (Arc ValidArc added)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Marked
open Destination Destination.Native

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {m s n : ℕ} {u : Record T m s}
    {mate : Tick → Option Tick} {L : ℕ → Space n mate}
    {ι : Type} {S : ι → Segment} {t : State ι} {d : ℕ}

theorem arc_pl (u : Record T m s) {e : Arc} (ok : ValidArc T e) (r : Bool) :
    PLOn (arcMap u ok).dom ((arcMap u ok).level r) :=
  of_clock (entryClock ok r) (arcMap u ok).convex

theorem arc_clock (u : Record T m s) {e : Arc} (ok : ValidArc T e) (r : Bool) :
    Clock ((arcMap u ok).level r) := entryClock ok r

theorem canonical (step : GeometricStep S t d G T H J K) (u : Record T m s)
    (P : PendingSet (added G H K) L m (fresh G H K u.R)) :
    ∃ Q : PendingSet (added G H K) (fun i => layer (L i)) m (fresh G H K u.R),
      Q.ids = P.ids ∧ ∀ e, ∃ ok : ValidArc T e.val, (Q.pending e).pair = arcMap u ok := by
  let X := added G H K
  obtain ⟨_,_,ok,apart,graph⟩ := fresh_arcs step u.R
  let val : ∀ e ∈ X, ValidArc T e := fun e h => (ok e h).1
  let pair (e : X) := arcMap u (val e.val e.property)
  have exactGraph (a b : Tick) : fresh G H K u.R a b ↔
      ∃ e : X, ∃ x, (pair e).dom x ∧ (pair e).tip false x = a ∧ (pair e).tip true x = b := by
    constructor
    · intro h
      obtain ⟨e,he,x,hx,ha,hb⟩ := (graph a b).mp h
      exact ⟨⟨e,he⟩,x,hx,ha,hb⟩
    · rintro ⟨e,x,hx,ha,hb⟩
      exact (graph a b).mpr ⟨e.val,e.property,x,hx,ha,hb⟩
  have safe (e : X) (x : ℝ) (hx : (pair e).dom x) (i : Bool) :
      mate ((pair e).tip i x) = none ∧
      ∀ v, v < m → (layer (L v)).covered ((pair e).tip i x).1 ∧
        (layer (L v)).pathOnly ((pair e).tip i x).1 := by
    obtain ⟨f,y,hy,a,b⟩ := (P.graph _ _).mp ((exactGraph _ _).mpr ⟨e,x,hx,rfl,rfl⟩)
    have eq : (pair e).tip i x = (P.pending f).pair.tip i y := by
      cases i
      · exact a.symm
      · exact b.symm
    rw [eq]
    exact ⟨(P.pending f).free y hy i,fun j hj =>
      ⟨(covered _ _).mpr ((P.pending f).covered y hy i j hj),
       (pathOnly _ _).mpr ((P.pending f).path y hy i j hj)⟩⟩
  let pend (e : X) : Pending ℝ m (fun i => layer (L i)) :=
    ⟨pair e,fun x h i => (safe e x h i).1,
      fun x h i j hj => ((safe e x h i).2 j hj).1,
      fun x h i j hj => ((safe e x h i).2 j hj).2⟩
  refine ⟨⟨P.ids,P.nodup,P.all,P.count,pend,
    fun _ _ => Iff.rfl,fun e i => arcMap_full u (val _ e.property) i,?_,exactGraph⟩,rfl,
    fun e => ⟨val _ e.property,rfl⟩⟩
  intro e f i j x y hx hy h
  obtain ⟨eq,ij,xy⟩ := arcMap_unique u val apart e.property f.property
    (i:=i) (j:=j) (x:=x) (y:=y) hx hy h
  exact ⟨Subtype.ext eq,ij,xy⟩

end MISR.Integration.RealPL
