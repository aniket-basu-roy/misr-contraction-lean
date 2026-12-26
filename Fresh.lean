module
public import FreshMaps
public import DestinationSim
@[expose] public section

namespace MISR.Integration.Destination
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
variable {M : Fin (m k) → Family (s k)} {D : Fin (m k) → Set (Slice (s k))}
    {W : Fin (m k) → Paths}
    {Y : ℕ → Space (capacity k q b) (priorMate r (change G J r.R u.R))}

theorem freshPort (step : GeometricStep S t d G T H J K)
    (bd : Bounded G H J K r.R u.R)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y)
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
    have h := (out.outputs v).exactLayer
    refine ⟨(h.cover x).mpr loc,h.away x ?_⟩
    rintro ⟨_,⟨p,hp,rfl⟩,occ⟩
    obtain ⟨a,_,tr⟩ := transport_position hp.2.2 occ
    exact no a tr

structure PendingSet (X : Set Arc) {mate : Tick → Option Tick}
    (L : ℕ → Space n mate) (m : ℕ) (E : Lax610153.Walks.System) where
  ids : List X
  nodup : ids.Nodup
  all : ∀ i, i ∈ ids
  count : ids.length = X.ncard
  pending : X → Pending ℝ m L
  span : ∀ i x, (pending i).pair.dom x ↔ x ∈ i.val.span
  full : ∀ i, (pending i).FullLegs
  matching : ∀ a b i j x y, (pending a).pair.dom x → (pending b).pair.dom y →
    (pending a).pair.tip i x = (pending b).pair.tip j y → a = b ∧ i = j ∧ x = y
  graph : ∀ a b, E a b ↔ ∃ e x, (pending e).pair.dom x ∧
    (pending e).pair.tip false x = a ∧ (pending e).pair.tip true x = b

theorem pendingFamily (step : GeometricStep S t d G T H J K)
    (bd : Bounded G H J K r.R u.R)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y) :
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
    · exact freshPort step bd out _ _ (.inl (points e x hx))
    · exact freshPort step bd out _ _ (.inr (points e x hx))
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

end MISR.Integration.Destination
