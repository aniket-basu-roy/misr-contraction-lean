module
public import Merge
public import PathLayer
public import RingLayer
public import Ready
public import ReadLayer
@[expose] public section

namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (onRing Ready protectedPairs)
open Lax610153.RowAccounting
open Lax610153.Strips (Tiling locations)
open MISR.Walk MISR.Walk.Overlay

abbrev Family := Lax610153.StripFamily.Layer
abbrev Paths := Set Lax610153.Strips.Strip
variable {mate : Tick → Option Tick} {B : Cell} {T : Source B} {m s n z : ℕ}
    {u : Record T m s} {M : Family s} {W : Paths}

def allow (C : Cycle s) (w : Word Tick) : Prop :=
  Switches flip w ∧ ∀ e ∈ w, guard C e.1 e.2

structure Complete (u : Record T m s) (M : Family s) (W : Paths)
    (G : Space n mate) : Prop where
  cover : ∀ x : Tick, G.covered x.1 ↔ x ∈ states u
  unique : Owns G (states u)
  away : ∀ x : Tick, ¬ onRing M.rings x → G.pathOnly x.1
  path : ∀ x y, M.path x y ↔ G.Primitive x y ∧ G.pathOnly x.1
  cyclic : ∀ C ∈ M.rings, ∃ j, (G.rows j).cyclic = true ∧ (∃ t, (G.rows j).dom t) ∧
    (G.rows j).d+1 = C.len ∧ (∀ x : Tick, G.touches j x ↔ occupies C C.base x) ∧
    G.cyclicWords j = allow C
  exactPairs : ∀ x y, G.offer [(x,y)] ↔ protectedPairs M x y
  count : Plan.Round.size G ≤ layerRows M W
  rows : rowsAt G ≤ layerRows M W

private theorem guardTouch {C : Cycle s} {x y : Tick} (h : guard C x y) :
    occupies C C.base x ∧ occupies C C.base y := by
  obtain ⟨_,_,h⟩ := h
  rcases h with ⟨a,ha,i,hi,b,hb,j,hj,_,rfl,rfl⟩ | ⟨a,ha,i,hi,b,hb,j,hj,_,rfl,rfl⟩
  · exact ⟨⟨a,ha.1,i,hi,rfl⟩,⟨b,hb.1,j,hj,rfl⟩⟩
  · exact ⟨⟨b,hb.1,j,hj,rfl⟩,⟨a,ha.1,i,hi,rfl⟩⟩

private theorem allowOne {C : Cycle s} {x y : Tick} :
    allow C [(x,y)] ↔ guard C x y := by
  simp [allow,Switches]

private theorem ringOffer {R : Space n mate}
    (ring : RingRealization u M.rings allow R) (x y : Tick) :
    R.offer [(x,y)] ↔ ∃ C ∈ M.rings, guard C x y := by
  constructor
  · rintro (h|⟨j,e,t,ht,_⟩|⟨j,_,perm,all⟩)
    · contradiction
    · exact absurd ((ring.rows j ⟨t,ht⟩).1.symm.trans e) (by decide)
    · obtain ⟨i,t,_,ht,_⟩ := (all _ List.mem_cons_self).1
      obtain ⟨_,C,hC,_,_,eq⟩ := ring.rows j ⟨t,ht⟩
      rw [eq] at perm
      refine ⟨C,hC,?_⟩
      rcases perm with p|p
      · exact allowOne.mp p
      · obtain ⟨a,ha,e⟩ := allowOne.mp (show allow C [(y,x)] from p)
        exact ⟨a,ha,e.symm⟩
  · rintro ⟨C,hC,h⟩
    obtain ⟨j,e,_,_,touch,tab⟩ := ring.placed C hC
    refine .inr (.inr ⟨j,e,.inl (by rw [tab]; exact allowOne.mpr h),?_⟩)
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨(touch x).mpr (guardTouch h).1,(touch y).mpr (guardTouch h).2⟩

private theorem pathVertex {n : ℕ} {mate : Tick → Option Tick} {G : Space n mate}
    {x y : Tick} (h : G.Primitive x y) : G.covered x.1 := by
  obtain ⟨i,t,ht,k,hk,e⟩ := h
  rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨i,k,t,hk.le,ht,rfl⟩
  · exact ⟨i,k+1,t,hk,ht,rfl⟩

theorem assemble (ready : Ready u M z)
    (til : Tiling {x ∈ states u | ¬onRing M.rings x} M.path W)
    (links : ∀ x y, M.path x y → mate x = some y)
    (rings : ∀ C ∈ M.rings, ∀ x y, edges C C.base x y → mate x = some y)
    (pad : layerRows M W ≤ n) :
    ∃ G : Space (n+n) mate, Complete u M W G := by
  have rp := (ringSlots (M:=M) ready.cycles).2
  have a := strip_count til
  have p : W.ncard ≤ n := by unfold layerRows at pad; omega
  have c : M.rings.ncard ≤ n := by unfold layerRows at pad; omega
  obtain ⟨P,hP⟩ := pathLayer (mate:=mate) til ready.paired
    (fun x y h => ⟨pair_inside u x y (ready.sub x y h), ready.away x y h⟩)
    (fun _ h => ⟨⟨h.1.1,h.1.2⟩,h.2⟩)
    links p
  obtain ⟨R,hR⟩ := ringLayer ready.cycles rings c allow
  have d : Apart P R := by
    intro x e f
    exact ((hP.covered (x,false)).mp e).2 ((hR.covered (x,false)).mp f)
  have cov : ∀ x : Tick, (merge d).covered x.1 ↔ x ∈ states u := by
    intro x
    rw [merge_covered,hP.covered x,hR.covered x]
    constructor
    · rintro (⟨h,_⟩|⟨C,hC,t,ht,i,hi,e⟩)
      · exact h
      · have h := ready.cycles.inside C hC i hi t ht
        change x.1.1 ∈ T.U ∧ x.1.2 ∈ Set.Icc (u.R.lo x.1.1) (u.R.hi x.1.1)
        rw [← e]
        exact h
    · intro hx
      by_cases h : onRing M.rings x
      · exact .inr h
      · exact .inl ⟨hx,h⟩
  have away : ∀ x : Tick, ¬ onRing M.rings x → (merge d).pathOnly x.1 := by
    intro x hx
    unfold Layer.pathOnly
    apply Fin.addCases
    · intro j
      simp only [merge,Fin.addCases_left,hP.plain,implies_true]
    · intro j i t row
      simp only [Layer.rowAt,merge,Fin.addCases_right] at row
      exact (hx ((hR.covered x).mp ⟨j,i,t,row⟩)).elim
  refine ⟨merge d,cov,uniqueRows _ cov,away,?_,?_,?_,?_,?_⟩
  · intro x y
    rw [merge_edge,← hP.edge]
    constructor
    · intro e
      exact ⟨.inl e,away x (ready.away x y ((hP.edge _ _).mp e))⟩
    · rintro ⟨e|e,h⟩
      · exact e
      · obtain ⟨j,i,t,r⟩ := pathVertex e
        have bad := h (j.natAdd n) i t (by
          simpa only [Layer.rowAt,merge,Fin.addCases_right] using r)
        simp only [merge,Fin.addCases_right] at bad
        exact absurd ((hR.rows j ⟨t,r.2.1⟩).1.symm.trans bad) (by decide)
  · intro C h
    obtain ⟨j,hj,live,len,touch,tab⟩ := hR.placed C h
    refine ⟨j.natAdd n,?_⟩
    simp only [Layer.touches,Layer.rowAt,merge,Fin.addCases_right]
    exact ⟨hj,live,len,touch,tab⟩
  · intro x y
    rw [merge_offer,hP.offers,ringOffer (M:=M) hR]
    simp [Switches,protectedPairs]
  · rw [merge_size]
    exact Nat.add_le_add (hP.count.trans a) (hR.count.trans rp)
  · rw [merge_rows]
    exact Nat.add_le_add hP.rowCount hR.sharp

theorem Complete.reads {k i : ℕ} {u : Record T m (MISR.Integration.s k)}
    {M : Family (MISR.Integration.s k)} {L : ℕ → Space n mate}
    (h : Complete u M W (L i)) : Reads L i M where
  paths := fun x y => (h.path x y).mp
  cycles := by
    intro C hc
    obtain ⟨j,_,⟨t,ht⟩,len,_⟩ := h.cyclic C hc
    exact ⟨j,t,ht,len.symm⟩

end MISR.Integration.Destination
