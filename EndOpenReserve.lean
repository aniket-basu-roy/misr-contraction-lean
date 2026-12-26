module
public import CarveAll
public import Outcomes
public import GlobalFixed
@[expose] public section

/-! One reserve per physical pair, chosen from the birth stamp before any
center or end path is carved. A fixed pair has a protected singleton fiber
in every center. Both conclusions come from the same display that supplied
the page's actual tests. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Predecessor Lax610153Proofs Lax610153.Schedules
open Lax610153.Bands Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round MISR.Integration.RealPL
open MISR.Walk.Marked MISR.Integration.Election Reseal
open scoped Classical

variable {k n l : ℕ} {J : Type} {old : Tick → Option Tick}
    {G : ℕ → Space l old} {P : Plan J ℝ (m k) G}
    {R : Round P} {U : Displays P} {out : ℕ → Space n R.next}
    {v : Fin (m k)} {j : Fin n} {ι : Type}

/-- A single choice independent of the destination version and of every
choice of page, shift, clipping and orientation. -/
noncomputable def birthReserve (R : Round P) (U : Displays P) (e : Tick × Tick) :
    Option (Fin (m k)) :=
  (R.physicalStamp U e).bind fun w =>
    if h : Stamp.Residue w < m k then some ⟨Stamp.Residue w,h⟩ else none

theorem birthReserve_hit {e : Tick × Tick} {w : Stamp.Value (m k)}
    (hw : R.physicalStamp U e = some w) (he : Stamp.Residue w = v.val) :
    birthReserve R U e = some v := by
  have h : Stamp.Residue w < m k := he.symm ▸ v.isLt
  rw [birthReserve,hw,Option.bind_some,dif_pos h]
  exact congrArg some (Fin.ext he)

/-- The two descriptions of a nonempty slot name the same original
atom, even in the absence of any actual marks. -/
theorem FreshPage.owner (p : FreshPage R U out v j) {b : Label J (m k) l}
    (live : ∃ t, ((out v.val).rows j).dom t)
    (internal : (P.pending b.1).InternalAt b.2 v)
    (rows : (out v.val).rows j = R.primitive v b) : p.a = b := by
  have h : HasEnds P b ((out v.val).rows j) := by
    rw [rows]
    exact primitive_ends R internal
  obtain ⟨t,ht⟩ := live
  obtain ⟨q,f⟩ := p.ends
  obtain ⟨r,g⟩ := h
  obtain ⟨x,hx,ex⟩ := (f t ht).1
  obtain ⟨y,hy,ey⟩ := (g t ht).1
  exact (P.identify (a:=p.a) (b:=b) ((P.batch _).closed q x hx).1
    ((P.batch _).closed r y hy).1 (ex.symm.trans ey)).1

section
variable {M S i : ℕ} {T : Physical} {D : Book M i T}
    {d : BeforeTrim S D} {e : Tick × Tick}

/-- A physical return connecting the ends of the very same parameter
fiber is retained on the closed singleton, whichever cut is chosen. -/
theorem BeforeTrim.Exact.stationary (exactGraph : d.Exact) (u : Fin S)
    (hit : D.turn e) {t : ℝ} (ht : T.dom t)
    (shape : e = (T.tip true t,T.tip false t) ∨ e = (T.tip false t,T.tip true t)) :
    Stationary (center u d.cycle) e := by
  have turn : D.turn (T.tip true t,T.tip false t) := by
    rcases shape with he|he
    · exact he ▸ hit
    · rw [he] at hit
      exact D.unturn _ hit
  have eq := exactGraph t t ht ht turn
  have mid : T.level 0 t ∈ middle u d.cycle :=
    core_fixed ⟨_,⟨t,ht,rfl⟩,rfl⟩ eq.symm
  have base : forward T t 0 ∈ (center u d.cycle).base := ⟨⟨t,ht,rfl⟩,mid⟩
  have mem : forward T t 0 ∈ part (center u d.cycle) {T.level 0 t} := ⟨base,rfl⟩
  have edge : arc (center u d.cycle) (part (center u d.cycle) {T.level 0 t})
      (T.tip true t) (T.tip false t) := by
    refine ⟨_,mem,T.d,Nat.lt_succ_self _,_,mem,0,Nat.zero_lt_succ _,
      .inr ⟨rfl,eq,rfl⟩,?_,?_⟩
    · change d.cycle.row T.d (forward T t 0) = _
      rw [d.at_start ht]
      rfl
    · change other (d.cycle.row 0 (forward T t 0)) = _
      rw [d.at_start ht,forward,twice]
      rfl
  refine ⟨T.level 0 t,⟨_,base,rfl⟩,eq.symm,?_⟩
  rcases shape with rfl|rfl
  · exact .inl edge
  · exact .inr edge

end

/-- The fixed-coordinate test in the source display implies literal
coincidence of the two parameters in the output primitive strip. -/
theorem primitive_fixed {b : Label J (m k) l} {w : Fin (m k)}
    (A : Charts (P.pending b.1) b.2 w) (c : MISR.Walk.Marked.Complete ℝ)
    (ts : List {t // (P.pending b.1).cell b.2 t}) (res : Fin (m k))
    (batch : P.batch b = A.batch c ts res)
    (internal : (P.pending b.1).InternalAt b.2 v)
    (t : {t // (P.pending b.1).cell b.2 t}) (both : Both (B:=P) b t.val)
    (same : (P.pending b.1).coordinate w false t.val t.property =
      (P.pending b.1).coordinate w true t.val t.property)
    (R : Round P) :
    let T := R.primitive v b
    let e := ((P.pending b.1).pair.tip false t.val,(P.pending b.1).pair.tip true t.val)
    T.dom t.val ∧ (e = (T.tip true t.val,T.tip false t.val) ∨
      e = (T.tip false t.val,T.tip true t.val)) := by
  intro T e
  let q := (b.2 v false).2
  have dom : T.dom t.val := (R.primitive_dom v internal _).mpr (both false)
  have ready : A.ready c ts res t.val := by
    rw [Both,batch] at both
    exact both
  have fixed : A.swapAddress true t.val = t.val := by
    rw [Charts.swapAddress,(P.pending b.1).rowEval_eq w true t.property,← same]
    exact A.conflict.addr_of_coordinate false t.property
  have start : T.tip q t.val = (P.pending b.1).pair.tip false t.val :=
    R.tip v (.inl b) false dom
  have stop : T.tip (!q) (A.swapAddress true t.val) = (P.pending b.1).pair.tip true t.val :=
    A.return_tip c ts res internal ready
  rw [fixed] at stop
  refine ⟨dom,?_⟩
  cases h : q with
  | false =>
    rw [h] at start stop
    exact .inr (Prod.ext start.symm stop.symm)
  | true =>
    rw [h] at start stop
    exact .inl (Prod.ext start.symm stop.symm)

section
variable {F : MISR.Walk.Marked.Family J ℝ (m k) G} {a : Fin (m k)}
    {R : Round (F.plan completeReal a)} {out : ℕ → Space n R.next}

/-- Inverting the family's display recovers the submitted marks, and
the very same residue and order used in the election. -/
theorem treatment_of_display {b : Label J (m k) l} {w : Fin (m k)}
    {A : Charts (F.pending b.1) b.2 w} {c : MISR.Walk.Marked.Complete ℝ}
    {ts : List {t // (F.pending b.1).cell b.2 t}} {res : Fin (m k)}
    {eq : (F.plan completeReal a).batch b = A.batch c ts res}
    (display : F.displays completeReal a b = .moving A c ts res eq) :
    F.treatment b = .returning w A ts ∧ c = completeReal ∧ res = a := by
  cases h : F.treatment b with
  | plain bad => exact (bad ⟨w,A.conflict⟩).elim
  | returning w' A' ts' =>
    obtain ⟨_,g⟩ := F.displays_at completeReal a b A' ts' h
    have e := g.symm.trans display
    cases e
    exact ⟨rfl,rfl,rfl⟩

theorem internal_page (X : Sample F ι) (i : ι) (yes : X.resolve a i)
    (pk : R.Packed (R.table (F.displays completeReal a)) out)
    (pages : Pages R (F.displays completeReal a) out) (v : Fin (m k))
    (internal : (F.pending (X.key i).1).InternalAt (X.key i).2 v)
    (keep : R.omitIndex (X.key i) ≠ v) :
    ∃ z : Slots R (F.displays completeReal a) out, z.val.1 = v ∧
      (pages z).book.turn (X.physical i false, X.physical i true) := by
  have both : Both (B:=F.plan completeReal a) (X.key i) (X.x i).val := yes.2
  obtain ⟨j,rows,words⟩ := R.primitive_kept _ out pk v (X.key i) internal ⟨_,both false⟩
  have live : ∃ t, ((out v.val).rows j).dom t := by
    rw [rows]
    exact ⟨_,(R.primitive_dom v internal _).mpr (both false)⟩
  let z : Slots R (F.displays completeReal a) out :=
    ⟨(v,j),live,X.key i,internal,keep,rows,words⟩
  refine ⟨z,rfl,?_⟩
  rw [(pages z).graph,(pages z).owner live internal rows]
  exact ⟨_,false,both,rfl,rfl⟩

private theorem reserve_reading (X : Sample F ι) (i : ι) (yes : X.resolve a i)
    {T : Physical} {D : Book (m k) v.val T} (d : BeforeTrim (s k) D)
    (exactGraph : d.Exact) (u : Fin (s k))
    (hit : D.turn (X.physical i false, X.physical i true))
    (away : birthReserve R (F.displays completeReal a)
      (X.physical i false, X.physical i true) ≠ some v)
    (internal : (F.pending (X.key i).1).InternalAt (X.key i).2 v)
    (row : T = R.primitive v (X.key i))
    (read : R.Reading (X.key i) v (F.displays completeReal a) D) :
    Authorized D (X.physical i false, X.physical i true) ∨
      Stationary (center u d.cycle) (X.physical i false, X.physical i true) := by
  have both : Both (B:=F.plan completeReal a) (X.key i) (X.x i).val := yes.2
  obtain ⟨w,A,c,ts,res,eq,disp,test⟩ := read
  obtain ⟨treated,rfl,residue⟩ := treatment_of_display disp
  subst res
  have mem : X.x i ∈ ts := by
    have h := X.listed i
    rw [treated] at h
    exact h
  have uncut := yes.1
  rw [Sample.Cut,treated] at uncut
  let H := F.pending (X.key i).1
  by_cases same : H.coordinate w false (X.x i).val (X.x i).property =
      H.coordinate w true (X.x i).val (X.x i).property
  · right
    have shape := primitive_fixed A completeReal ts a eq internal (X.x i) both same R
    rw [← row] at shape
    exact exactGraph.stationary u hit shape.1 shape.2
  · left
    obtain ⟨hw,_,auth⟩ := test (X.x i) mem both same uncut false
    exact auth.mpr (fun hv => away (birthReserve_hit hw hv))

/-- Simultaneously in all versions, a resolved actual return belongs
to the native authorization test or to a fixed fiber in the center,
except possibly in its one birth-residue version. -/
theorem reserve_hit (X : Sample F ι) (i : ι) (yes : X.resolve a i)
    (z : Slots R (F.displays completeReal a) out)
    (p : FreshPage R (F.displays completeReal a) out z.val.1 z.val.2) (u : Fin (s k))
    (hit : p.book.turn (X.physical i false, X.physical i true))
    (away : birthReserve R (F.displays completeReal a)
      (X.physical i false, X.physical i true) ≠ some z.val.1) :
    Authorized p.book (X.physical i false, X.physical i true) ∨
      Stationary (center u p.d.cycle) (X.physical i false, X.physical i true) := by
  obtain ⟨live,b,internal,_,rows,_⟩ := z.property
  have owner := p.owner live internal rows
  have key : p.a = X.key i := by
    have ret := hit
    rw [p.graph] at ret
    obtain ⟨x,r,both,e,_⟩ := ret
    exact ((F.plan completeReal a).identify (a:=p.a) (b:=X.key i)
      (((F.plan completeReal a).batch p.a).closed r x (both r)).1
      (X.x i).property e).1
  rw [← owner,key] at rows internal
  have read := p.reading
  rw [key] at read
  exact reserve_reading X i yes p.d p.exactGraph u hit away internal rows read

end
end MISR.Integration.Destination.Native.Render
