module
public import RenderStrip
@[expose] public section

/-! Tiling and sharp storage cost. Each displayed row is charged to the
corresponding live slot of the same kind, without any interval refinement. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.Paths Lax610153.Strips Lax610153.ItineraryWindows
open Lax610153.CyclicStrip Lax610153.Predecessor Lax610153Proofs
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {t : ℝ} {i : ℕ} {x y : Tick}

abbrev Ticket (n : ℕ) := (_ : Fin n) × ℕ

noncomputable def live (L : Space n mate) : Finset (Ticket n) :=
  (liveIndices (fun j => (L.rows j).dom)).toFinset.sigma
    (fun j => Finset.range ((L.rows j).d + 1))

def units (L : Space n mate) (b : Bool) :=
  {p : Ticket n | p ∈ live L ∧ (L.rows p.1).cyclic = b}

theorem units_finite (L : Space n mate) (b : Bool) : (units L b).Finite :=
  (live L).finite_toSet.subset (fun _ h => h.1)

theorem unit_iff {b : Bool} :
    (⟨j,i⟩ : Ticket n) ∈ units L b ↔
      (∃ u, (L.rows j).dom u) ∧ i ≤ (L.rows j).d ∧ (L.rows j).cyclic = b := by
  simp only [units,Set.mem_ofPred_eq,live,Finset.mem_sigma,List.mem_toFinset,
    mem_liveIndices,Finset.mem_range,Nat.lt_succ_iff,and_assoc]

theorem units_sum (L : Space n mate) :
    (units L false).ncard + (units L true).ncard = rowsAt L := by
  have disj : Disjoint (units L false) (units L true) :=
    Set.disjoint_left.mpr (fun _ a b => Bool.false_ne_true (a.2.symm.trans b.2))
  have union : units L false ∪ units L true = ↑(live L) := by
    ext p
    simp only [units,Set.mem_union,Set.mem_ofPred_eq,Finset.mem_coe]
    cases (L.rows p.1).cyclic <;> simp
  rw [← Set.ncard_union_eq disj (units_finite _ _) (units_finite _ _),union,Set.ncard_coe_finset]
  have nd : (liveIndices (fun j => (L.rows j).dom)).Nodup := (List.nodup_finRange _).filter _
  simp only [live,Finset.card_sigma,Finset.card_range,List.sum_toFinset _ nd]
  rfl

def plainSlots (L : Space n mate) :=
  {j : Fin n | (∃ t, (L.rows j).dom t) ∧ (L.rows j).cyclic = false}

/-- The upstream rendering is generated from the stored primitive lists.
No path or band hypothesis enters. -/
theorem tiling (common : Common L r) :
    ∃ U : Destination.Paths, Tiling (pathDomain L) (path L) U ∧
      (locations U).ncard ≤ (units L false).ncard ∧ U.ncard ≤ (plainSlots L).ncard := by
  have choose : ∀ j, ∃ b, j ∈ plainSlots L →
      ∀ t, (L.rows j).dom t → chosen (L.rows j).d (readList (L.rows j) b t) := by
    intro j
    by_cases hj : j ∈ plainSlots L
    · obtain ⟨b,hb⟩ := select common hj.1 hj.2
      exact ⟨b,fun _ => hb⟩
    · exact ⟨false,fun h => (hj h).elim⟩
  let dir := fun j => (choose j).choose
  let showAt := fun j => display L j (dir j)
  let U := showAt '' plainSlots L
  let location := fun p : Ticket n => (showAt p.1,p.2)
  have code : locations U = location '' units L false := by
    ext q
    obtain ⟨a,i⟩ := q
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hi⟩
      exact ⟨⟨j,i⟩,unit_iff.mpr ⟨hj.1,hi,hj.2⟩,rfl⟩
    · rintro ⟨⟨j,k⟩,h,eq⟩
      obtain ⟨d,l,p⟩ := unit_iff.mp h
      rw [← eq]
      exact ⟨⟨j,⟨d,p⟩,rfl⟩,l⟩
  have finite : (locations U).Finite := code ▸ (units_finite L false).image location
  have count : (locations U).ncard ≤ (units L false).ncard := by
    rw [code]
    exact Set.ncard_image_le (units_finite _ _)
  refine ⟨U,⟨(Set.finite_univ.subset (Set.subset_univ _)).image _,?_,?_,?_,finite⟩,count,Set.ncard_image_le (Set.finite_univ.subset (Set.subset_univ _))⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact valid common hj.2 hj.1 ((choose j).choose_spec hj)
  · rintro _ ⟨j,hj,rfl⟩ i hi z ⟨x,hx,rfl⟩
    change i ≤ (L.rows j).d at hi
    obtain ⟨t,d,eq⟩ := (located (x:=(showAt j).route x i) (b:=dir j)
      common hj.2 hi).mp ⟨x,hx,rfl⟩
    have owner : L.rowAt j (index (L.rows j) (dir j) i) t ((showAt j).route x i).1 :=
      ⟨index_le _ hi,d,eq⟩
    exact ⟨⟨_,_,_,owner⟩,only (x:=(showAt j).route x i) owner hj.2⟩
  · rintro z ⟨⟨j,i,t,hi⟩,plain⟩
    have hj : j ∈ plainSlots L := ⟨⟨t,hi.2.1⟩,plain _ _ _ hi⟩
    let k := index (L.rows j) (dir j) i
    have hk := index_le (dir j) hi.1
    refine ⟨(showAt j,k),⟨⟨⟨j,hj,rfl⟩,hk⟩,?_⟩,?_⟩
    · apply (located (b:=dir j) common hj.2 hk).mpr
      rw [index_inv (dir j) hi.1]
      exact ⟨t,hi.2⟩
    · rintro ⟨q,l⟩ ⟨⟨⟨u,hu,rfl⟩,hl⟩,hit⟩
      change l ≤ (L.rows u).d at hl
      obtain ⟨v,d,eq⟩ := (located (x:=z) (b:=dir u) common hu.2 hl).mp hit
      obtain ⟨rfl,same,_⟩ := L.row_unique (t:=u) (k:=index (L.rows u) (dir u) l)
        (w:=v) hi ⟨index_le _ hl,d,eq⟩
      exact Prod.ext rfl ((index_inv (dir j) hl).symm.trans
        (congrArg (index (L.rows j) (dir j)) same.symm))

end MISR.Integration.Destination.Native.Render
