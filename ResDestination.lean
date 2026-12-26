module
public import ResBuild
@[expose] public section

/-! Joint native phase transfer, including a shared family of pending intervals. -/

namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record Progress)
open Lax610153.StripFamily (onRing Ready protectedPairs)
open Lax610153.RowAccounting (rendered totalRows)
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer
open Lax610153.CycleDivision Lax610153.Spines Lax610153.Combs Lax610153.Update
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k n q b : ℕ} {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {mate : Tick → Option Tick} {L : ℕ → Space n mate}
    {ι : Type} {S : ι → Segment} {w t : State ι} {d : ℕ}

open Lax610153.Intervals (Arc ValidArc added)
variable {M : Fin (m k) → Family (s k)} {V : Fin (m k) → Paths}
    {rows : Charts M}
    {Y : ℕ → Space (capacity k q b) (priorMate r (change G J r.R u.R))}

theorem freshPoint (step : GeometricStep S t d G T H J K)
    (bd : Bounded G H J K r.R u.R)
    (out : ∀ v : Fin (m k), Realized bd v L (M v) (rows v) q b (Y v.val))
    (x y : Tick) (edge : fresh G H K u.R x y ∨ fresh G H K u.R y x) :
    priorMate r (change G J r.R u.R) x = none ∧
    ∀ v : Fin (m k), (Y v.val).covered x.1 ∧ (Y v.val).pathOnly x.1 := by
  have no : ∀ a, ¬ change G J r.R u.R a x :=
    fun a e => encoded_disjoint step bd a x y e edge
  have loc : x ∈ states u := by
    have site (p : Lax610153.Copies.Copy) (hp : live G.U G.ports u.R p) :
        stamp u.R p ∈ states u := by
      refine ⟨?_,hp.2.1.le,hp.2.2.le⟩
      change p.1.1 ∈ T.U
      rw [step.next.groups]
      exact hp.1.1
    rcases edge with ⟨p,z,h,rfl,_⟩|⟨p,z,h,_,rfl⟩
    · exact site p (bd.pairsIn _ _ h).1
    · exact site z (bd.pairsIn _ _ h).2
  constructor
  · have empty : ¬ ∃ y, moved (change G J r.R u.R) r.P x y := by
      rintro ⟨_,a,_,h,_⟩
      exact no a h
    simp only [priorMate,lookup,dif_neg empty]
  · intro v
    obtain ⟨D,Z,div,_,_,away,_⟩ := (out v).source
    refine ⟨((out v).cover x).mpr loc,away x ?_⟩
    rintro ⟨_,⟨p,hp,rfl⟩,occ⟩
    obtain ⟨a,_,tr⟩ := transport_position hp.2.2 occ
    exact no a tr

theorem pending (step : GeometricStep S t d G T H J K)
    (bd : Bounded G H J K r.R u.R)
    (out : ∀ v : Fin (m k), Realized bd v L (M v) (rows v) q b (Y v.val)) :
    ∃ P : PendingSet (added G H K) Y (m k) (fresh G H K u.R),
      P.ids.length ≤ (meetings G H).ncard := by
  classical
  let X := added G H K
  obtain ⟨fin,sz,ok,apart,graph⟩ := fresh_arcs step u.R
  let val : ∀ e ∈ X, ValidArc T e := fun e h => (ok e h).1
  let chart (e : X) := arcMap u (val e.val e.property)
  have points (e : X) (x : ℝ) (hx : (chart e).dom x) :
      fresh G H K u.R ((chart e).tip false x) ((chart e).tip true x) :=
    (graph _ _).mpr ⟨e.val,e.property,x,hx,rfl,rfl⟩
  have safe (e : X) (x : ℝ) (hx : (chart e).dom x) (i : Bool) :
      priorMate r (change G J r.R u.R) ((chart e).tip i x) = none ∧
      ∀ v : Fin (m k), (Y v.val).covered ((chart e).tip i x).1 ∧
        (Y v.val).pathOnly ((chart e).tip i x).1 := by
    cases i
    · exact freshPoint step bd out _ _ (.inl (points e x hx))
    · exact freshPoint step bd out _ _ (.inr (points e x hx))
  let pend (e : X) : Pending ℝ (m k) Y :=
    ⟨chart e,fun x h i => (safe e x h i).1,
      fun x h i j hj => ((safe e x h i).2 ⟨j,hj⟩).1,
      fun x h i j hj => ((safe e x h i).2 ⟨j,hj⟩).2⟩
  let _ : Fintype X := fin.fintype
  let ids := (Finset.univ : Finset X).toList
  have count : ids.length = X.ncard := by
    simp only [ids, Finset.length_toList, Finset.card_univ, Set.fintypeCard_eq_ncard]
  refine ⟨⟨ids,Finset.nodup_toList _,by simp [ids],count,pend,
    fun _ _ => Iff.rfl, fun e i => arcMap_full u (val _ e.property) i,?_,?_⟩,count.le.trans sz⟩
  · intro e f i j x y hx hy h
    obtain ⟨eq,ij,xy⟩ := arcMap_unique u val apart e.property f.property
      (i:=i) (j:=j) (x:=x) (y:=y) hx hy h
    exact ⟨Subtype.ext eq,ij,xy⟩
  · intro a b
    constructor
    · intro h
      obtain ⟨e,he,x,hx,ha,hb⟩ := (graph a b).mp h
      exact ⟨⟨e,he⟩,x,hx,ha,hb⟩
    · rintro ⟨e,x,hx,rfl,rfl⟩
      exact points e x hx


variable [DecidableEq ι]

theorem destinationCuts (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u) (spines : T.M.ncard ≤ b)
    (src : Input r M V L q) (hk : 0 < k) (charts : Charts M)
    (inst : ∀ v, Installed (charts v) (L v.val))
    (make : ∀ (v : Fin (m k)) {D : Set (Slice (s k))}
      (div : Division (M v).rings (change G J r.R u.R) D),
      Classified (change G J r.R u.R) D → ∃ Z, Fits (charts v) div Z) :
    let F := change G J r.R u.R
    ∃ Y : ℕ → Space (capacity k q b) (priorMate r F),
      (∀ v : Fin (m k), Realized pr.bounded v L (M v) (charts v) q b (Y v.val)) ∧
      LocalLift (m k) (fromChange pr.bounded).send (oldOffers L) (oldOffers Y) ∧
      Staggered (Set Cell) ℝ (m k) (oldOffers Y) ∧ Invariant (m k) (oldOffers Y) ∧
      (∀ v : Fin (m k), Owns (Y v.val) (states u)) ∧
      ∃ P : PendingSet (added G H K) Y (m k) (fresh G H K u.R),
        P.ids.length ≤ (meetings G H).ncard ∧
        previousSize T + u.D.ncard + Plan.Round.total (m k) Y + P.ids.length
          ≤ 2^(30*m k)*(q+b) ∧
        previousSize T + u.D.ncard + primitiveRows (m k) Y + P.ids.length
          ≤ 2^(30*m k)*(q+b) := by
  intro F
  choose Z h using buildOne step pr spines src hk charts inst make
  have pos : 0 < m k := by unfold m; omega
  let Y := fun j : ℕ => Z (if hj : j < m k then ⟨j,hj⟩ else ⟨0,pos⟩)
  have out : ∀ v : Fin (m k), Realized pr.bounded v L (M v) (charts v) q b (Y v.val) := by
    intro v
    simpa only [Y,dif_pos v.isLt] using h v
  have lift : LocalLift (m k) (fromChange pr.bounded).send (oldOffers L) (oldOffers Y) :=
    fun j hj a _ hw => (out ⟨j,hj⟩).lift a hw
  have hist := Staggered.transfer src.history (fromChange pr.bounded).inj lift
  obtain ⟨P,small⟩ := pending step pr.bounded (rows:=charts) out
  have a := src.price
  unfold Lax610153.RowAccounting.size at a
  have g := step.count
  have h := pr.count
  have overhead : previousSize T + u.D.ncard + P.ids.length ≤ 90000*(q+b) := by
    omega
  refine ⟨Y,out,lift,hist,hist.invariant,fun v => (out v).unique,P,small,
    transferAllowance hk ?_ overhead,transferAllowance hk ?_ overhead⟩
  · unfold Plan.Round.total
    have g := sumPerVersion (List.finRange (m k)) (fun v => Plan.Round.size (Y v.val))
      (allowance k q b) (fun v => (out v).count)
    rw [List.length_finRange] at g
    exact g.trans (allowance_sum k q b)
  · unfold primitiveRows
    have g := sumPerVersion (List.finRange (m k)) (fun v => rowsAt (Y v.val))
      (allowance k q b) (fun v => (out v).rowsBound)
    rw [List.length_finRange] at g
    exact g.trans (allowance_sum k q b)

end MISR.Integration.Destination.Native.Reseal

namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (protectedPairs)
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer
open Lax610153.CycleDivision Lax610153.Spines Lax610153.Combs Lax610153.Update
open Lax610153.Definitions Lax610153.Extensions Lax610153.Deletions Lax610153.Required
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k n q b : ℕ} {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {mate : Tick → Option Tick} {L : ℕ → Space n mate}
    {v : Fin (m k)} {M : Family (s k)} {rows : Atlas (m k) v.val M}
    {bd : Bounded G H J K r.R u.R}
    {Y : Space (capacity k q b) (priorMate r (change G J r.R u.R))}
    {C : Cycle (s k)} {x y a c : Tick} {ι : Type} {S : ι → Segment} {t : State ι}
    {d : ℕ} {j : Rod} {e : Tick × Tick}

/-- Save a protected edge of a cycle from its actual old guard,
without requiring the caller to know which division was chosen. -/
theorem Realized.save (out : Realized bd v L M rows q b Y) (hc : C ∈ M.rings)
    (old : guard C a c)
    (ok : (rows C hc).flag (a,c) = false ∨ (rows C hc).authorized (a,c))
    (ax : change G J r.R u.R a x) (cy : change G J r.R u.R c y) :
    Y.offer [(x,y)] := by
  obtain ⟨D,Z,div,_,fit,_,pairs,_⟩ := out.source
  apply (pairs _ _).mpr
  apply protected_sub
  obtain ⟨z,hz,edge⟩ := old
  obtain ⟨W,hW,zw⟩ := div.cover _ hc _ hz
  by_cases live : saved (change G J r.R u.R) (C,W)
  · refine .inr ⟨transport C W (change G J r.R u.R),⟨(C,W),⟨hW,live⟩,rfl⟩,?_⟩
    rw [guard_transport (div.whole _ hW) live.2 bd.transfer]
    exact ⟨a,c,ax,cy,z,zw,edge⟩
  · have hp : (C,W) ∈ openedSet (change G J r.R u.R) D := ⟨hW,live⟩
    have big : piece (C,W) a c :=
      edges_weaken (fun _ hx => ⟨hx.1,(div.whole _ hW).2.2.2 z zw hx.2⟩) edge
    exact .inl ⟨a,c,ax,cy,.inr ⟨(C,W),hp,(fit _ hp).1 _ _ big (.inr ok)⟩⟩

/-- Geometrically surviving actual returns are seen by the destination
whenever their old protected edge occurs in an authorized run. -/
theorem Realized.saveActual (out : Realized bd v L M rows q b Y)
    (actual : ActualEdge A r.R j e) (geo : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (hc : C ∈ M.rings) (old : guard C e.1 e.2) (auth : (rows C hc).authorized e) :
    ∃ f, ActualEdge T u.R j f ∧ Sent (fromChange bd).send e f ∧ Y.offer [f] := by
  obtain ⟨f,af,sent⟩ := actual.transfer geo keep marks ok bd
  exact ⟨f,af,sent,out.save hc old (.inr auth) ((change_iff bd _ _).mp sent.1)
    ((change_iff bd _ _).mp sent.2)⟩

/-- Newly exposed formal edges also survive. The source classification
forces the gap disjunct on these edges, so no phase data is needed. -/
theorem Realized.exposed (out : Realized bd v L M rows q b Y) :
    let F := change G J r.R u.R
    ∃ D, ∃ Z : Split F D, ∃ div : Division M.rings F D, Classified F D ∧
      Fits rows div Z ∧ (∀ x y, Y.offer [(x,y)] ↔ allPairs (Z.next M) x y) ∧
      ∀ x y, protectedPairs (transported M F D) x y →
        ¬moved F (protectedPairs M) x y → Y.offer [(x,y)] := by
  obtain ⟨D,Z,div,why,fit,_,pairs,_⟩ := out.source
  refine ⟨D,Z,div,why,fit,pairs,?_⟩
  intro x y edge ng
  obtain ⟨p,hp,e⟩ := ((protected_iff div bd.transfer x y).mp edge).resolve_left ng
  have gap := movedGap div why hp e ng
  obtain ⟨a,c,ax,cy,old⟩ := e
  exact (pairs _ _).mpr (.inl ⟨a,c,ax,cy,.inr ⟨p,hp,(fit _ hp).1 _ _ old (.inl gap)⟩⟩)

end MISR.Integration.Destination.Native.Reseal
