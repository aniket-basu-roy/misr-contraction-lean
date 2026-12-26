module
public import Assemble
public import ReadCaps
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
    {ι : Type} [DecidableEq ι] {S : ι → Segment} {w t : State ι} {d : ℕ}

def allowance (k q b : ℕ) := 2^(15*m k)*(q+b)
def capacity (k q b : ℕ) := allowance k q b + allowance k q b

structure SourceData (r : Record A (m k) (s k)) (M : Fin (m k) → Family (s k))
    (V : Fin (m k) → Paths) (L : ℕ → Space n mate) (q : ℕ) : Prop where
  rings : ∀ v, Lax610153.StripFamily.Rings r (M v).rings
  paired : ∀ v, Paired (M v).path
  sub : ∀ v x y, (M v).path x y → r.P x y
  away : ∀ v x y, (M v).path x y → ¬onRing (M v).rings x
  tiling : rendered r M V
  read : ∀ v, Reads L v.val (M v)
  books : Nonempty (Catalog (m k) L)
  history : Staggered (Set Cell) ℝ (m k) (oldOffers L)
  price : Lax610153.RowAccounting.size r M V ≤ q

variable {M : Fin (m k) → Family (s k)} {V : Fin (m k) → Paths}

noncomputable def priorMate (r : Record A (m k) (s k))
    (F : Lax610153.Walks.System) := lookup (moved F r.P)

structure Constructed (r : Record A (m k) (s k)) (u : Record T (m k) (s k))
    (F : Lax610153.Walks.System) (M : Family (s k)) (q b : ℕ)
    (D : Set (Slice (s k))) (W : Paths)
    (Y : Space (capacity k q b) (priorMate r F)) : Prop where
  division : Division M.rings F D
  output : MixedOutput u M F D W
  exactLayer : Complete u (transported M F D) W Y
  price : layerRows (transported M F D) W ≤ allowance k q b
  pairs : ∀ x y, Y.offer [(x,y)] ↔
    moved F (protectedPairs M) x y ∨ ∃ p ∈ openedSet F D, moved F (piece p) x y

theorem oneVersion (step : GeometricStep S t d G T H J K) (pr : Progress w t G H J K r u)
    (spines : T.M.ncard ≤ b) (src : SourceData r M V L q) (hk : 0 < k) (v : Fin (m k)) :
    let F := change G J r.R u.R
    ∃ D W Y, Constructed r u F (M v) q b D W Y := by
  intro F
  have ready := readyOfTiling (src.rings v) (src.paired v) (src.sub v) (src.away v) (src.tiling v)
  have hq := src.price
  unfold Lax610153.RowAccounting.size at hq
  have old : layerRows (M v) (V v) ≤ totalRows M V := by
    unfold totalRows
    exact Finset.single_le_sum (f:=fun i => layerRows (M i) (V i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  obtain ⟨book⟩ := src.books
  obtain ⟨D,div,W,out,price⟩ :=
    mixedOfReads (q:=q) step pr ready (src.read v) book src.history hk
      (by omega) (by omega) spines
  have pair := moved_matching pr.bounded.transfer r.pairs
  have used (x y : Tick) (h : allPairs (transported (M v) F D) x y) :
      priorMate r F x = some y := by
    apply (lookup_iff pair.matching x y).mpr
    obtain ⟨a,c,ax,cy,e⟩ := projectAll div pr.bounded.transfer x y h
    refine ⟨a,c,ax,cy,?_⟩
    rcases e with e|⟨C,hC,e⟩
    · exact src.sub v _ _ e
    · exact (src.rings v).sub C hC a c e
  obtain ⟨Y,hY⟩ := assemble (n:=allowance k q b) out.ready out.tiling
    (fun x y h => used x y (.inl h)) (fun C hc x y h => used x y (.inr ⟨C,hc,h⟩)) price
  exact ⟨D,W,Y,div,out,hY,price,fun x y =>
    (hY.exactPairs x y).trans (protected_iff div pr.bounded.transfer x y)⟩

private theorem sumOfBounds {I : Type} (l : List I) (f : I → ℕ) (a : ℕ)
    (h : ∀ i, f i ≤ a) : (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ a]
    exact Nat.add_le_add (h i) ih

theorem allowance_sum (k q b : ℕ) :
    m k * allowance k q b ≤ 2^(16*m k)*(q+b) := by
  have low : m k ≤ 2^(m k) := (m_le k).trans
    (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  unfold allowance
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ low).trans
  rw [← Nat.pow_add,show m k + 15*m k = 16*m k by omega]

structure Simultaneous (r : Record A (m k) (s k)) (u : Record T (m k) (s k))
    (F : Lax610153.Walks.System) (M : Fin (m k) → Family (s k)) (q b : ℕ)
    (D : Fin (m k) → Set (Slice (s k))) (W : Fin (m k) → Paths)
    (Y : ℕ → Space (capacity k q b) (priorMate r F)) : Prop where
  outputs : ∀ v, Constructed r u F (M v) q b (D v) (W v) (Y v.val)
  unique : ∀ v : Fin (m k), Owns (Y v.val) (states u)
  reads : ∀ v : Fin (m k), Reads Y v.val (transported (M v) F (D v))
  rendered : Lax610153.RowAccounting.rendered u (fun v => transported (M v) F (D v)) W
  total : Plan.Round.total (m k) Y ≤ 2^(16*m k)*(q+b)
  rows : primitiveRows (m k) Y ≤ 2^(16*m k)*(q+b)
  raw : totalRows (fun v => transported (M v) F (D v)) W ≤ 2^(16*m k)*(q+b)

theorem simultaneous (step : GeometricStep S t d G T H J K) (pr : Progress w t G H J K r u)
    (spines : T.M.ncard ≤ b) (src : SourceData r M V L q) (hk : 0 < k) :
    ∃ D W Y, Simultaneous r u (change G J r.R u.R) M q b D W Y := by
  have ver : ∀ v : Fin (m k), ∃ D W Y,
      Constructed r u (change G J r.R u.R) (M v) q b D W Y :=
    fun v => oneVersion step pr spines src hk v
  choose D W Z h using ver
  have pos : 0 < m k := by unfold m; omega
  let Y := fun j : ℕ => Z (if hj : j < m k then ⟨j,hj⟩ else ⟨0,pos⟩)
  have out : ∀ v : Fin (m k), Constructed r u (change G J r.R u.R) (M v)
      q b (D v) (W v) (Y v.val) := by
    intro v
    simpa only [Y,dif_pos v.isLt] using h v
  refine ⟨D,W,Y,out,fun v => (out v).exactLayer.unique,
    fun v => (out v).exactLayer.reads, fun v => (out v).output.tiling,?_,?_,?_⟩
  · unfold Plan.Round.total
    have g := sumOfBounds (List.finRange (m k)) (fun v => Plan.Round.size (Y v.val))
      (allowance k q b) (fun v => (out v).exactLayer.count.trans (out v).price)
    rw [List.length_finRange] at g
    exact g.trans (allowance_sum k q b)
  · unfold primitiveRows
    have g := sumOfBounds (List.finRange (m k)) (fun v => rowsAt (Y v.val))
      (allowance k q b) (fun v => (out v).exactLayer.rows.trans (out v).price)
    rw [List.length_finRange] at g
    exact g.trans (allowance_sum k q b)
  · let cost := fun v => layerRows (transported (M v) (change G J r.R u.R) (D v)) (W v)
    have h₁ : ∑ v, cost v ≤ ∑ _v : Fin (m k), allowance k q b :=
      Finset.sum_le_sum (fun v _ => (out v).price)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h₁
    exact h₁.trans (allowance_sum k q b)

end MISR.Integration.Destination
