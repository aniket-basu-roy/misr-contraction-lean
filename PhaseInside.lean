module
public import PhaseJumps
public import RunGlue
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone zone_mono)
namespace Mount
variable {m n s i : ℕ} {T : Physical} {D : Book m i T} (H : Mount D) (q : Phase D)

variable {mate : Tick → Option Tick} {L : Space n mate} {p : Slice s}
    {a : RowChart m i L p.1} (M : Mount a.book)

private theorem coordEq {slot : Fin n} {u v : ℝ} {r t : Bool}
    (d : (L.rows slot).dom u) (h : (L.rows slot).dom v)
    (eq : (L.rows slot).tip r u = (L.rows slot).tip t v) : u = v := by
  have x := L.terminal_row (s:=slot) (r:=r) d
  rw [eq] at x
  exact (L.row_unique x (L.terminal_row (s:=slot) (r:=t) h)).2.2

theorem turnInside {x y : Tick} (hx : x ∈ part p.1 p.2) (hy : y ∈ part p.1 p.2)
    (step : time y = p.1.h (time x))
    (auth : Authorized a.book (p.1.row (L.rows a.slot).d x,other (p.1.row 0 y))) :
    ∃ b : Phase a.book, time x ∈ M.region (p:=p) b ∧ time y ∈ M.region (p:=p) b := by
  obtain ⟨Q,ok,e⟩ := auth
  obtain ⟨j,hj,eq⟩ := Q.singleJump e (a.book.hot _ (a.turn _ hx.1 _ hy.1 step))
  have ok' := ok
  obtain ⟨k,valid,who,en,same⟩ := ok'
  let b : Phase a.book := ⟨Q.b,k,valid,who,en,zone (a.book.system.family Q.b).size k Q.lo⟩
  have both (d : ℕ) (hd : d ≤ Q.n) : M.Own b (M.addr Q.b (Q.point d)) := by
    obtain ⟨lo,hi⟩ := Q.bounds hd
    exact ⟨_,_,Q.valid hd,Q.owned d,le_antisymm
      ((zone_mono _ _ hi).trans same.ge) (zone_mono _ _ lo),rfl⟩
  obtain ⟨u,_,exit,_⟩ := M.realize Q ok j hj.le
  obtain ⟨v,entry,_,_⟩ := M.realize Q ok (j+1) hj
  have fx : M.addr Q.b (Q.point j) = a.coord x :=
    coordEq u (a.live _ hx.1) (exit.trans ((Prod.mk.inj eq).1.symm.trans
      (rightTip (a:=a) (p:=p) hx.1).symm))
  have fy : M.addr Q.b (Q.point (j+1)) = a.coord y :=
    coordEq v (a.live _ hy.1) (entry.trans ((Prod.mk.inj eq).2.symm.trans
      (leftTip (a:=a) (p:=p) hy.1).symm))
  exact ⟨b,⟨hx.2,x,hx.1,rfl,fx ▸ both j hj.le⟩,⟨hy.2,y,hy.1,rfl,fy ▸ both (j+1) hj⟩⟩

theorem regionLift (reg : Regular p.1) (b : Phase a.book) {V : Set ℝ}
    (sub : V ⊆ M.region (p:=p) b) {w : Word Tick} (sw : Switches flip w)
    (each : ∀ e ∈ w, edges p.1 (part p.1 V) e.1 e.2) : L.offer w := by
  by_cases empty : w = []
  · exact .inl empty
  refine a.book.native_offer a.stored ⟨sw,fun f hf =>
    a.book.forget (a.arcOfEdge (W:=V) (each f hf)),.inr ?_⟩
  apply glueRuns a.book.opposite M.deterministic empty sw
  intro e he
  rcases each e he with f|f
  · exact M.regionArc reg b sub f
  · exact reverseAuth (M.regionArc reg b sub f)

end Mount
end MISR.Integration.Destination.Native
