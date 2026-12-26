module
public import CutLift
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Strips Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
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

variable {M : Fin (m k) → Family (s k)} {V : Fin (m k) → Paths}


structure Realized (h : Bounded G H J K r.R u.R)
    (v : Fin (m k)) (L : ℕ → Space n mate) (N₀ : Family (s k))
    (rows : Rows (m k) v.val (L v.val) N₀) (q b : ℕ)
    (Y : Space (capacity k q b) (priorMate r (change G J r.R u.R))) : Prop where
  cover : ∀ x : Tick, Y.covered x.1 ↔ x ∈ states u
  unique : Owns Y (states u)
  lift : ∀ w, Y.offer w → ∃ t, Carries (fromChange h).send t w ∧ (L v.val).offer t
  count : Plan.Round.size Y ≤ allowance k q b
  rowsBound : rowsAt Y ≤ allowance k q b
  source : let F := change G J r.R u.R
           ∃ D, ∃ Z : Split F D, ∃ div : Division N₀.rings F D, Classified F D ∧ Fitted rows div Z ∧
             (∀ x, ¬onRing (frozen F D) x → Y.pathOnly x.1) ∧
             (∀ x y, Y.offer [(x,y)] ↔ protectedPairs (Z.next N₀) x y) ∧
             (∀ x y, moved F (Z.rel N₀) x y ↔ Y.Primitive x y ∧ Y.pathOnly x.1) ∧
             ∃ W, Tiling {x ∈ states u | ¬onRing (frozen F D) x} (moved F (Z.rel N₀)) W ∧
               layerRows (Z.next N₀) W ≤ allowance k q b

theorem buildOne (step : GeometricStep S t d G T H J K) (pr : Progress w t G H J K r u)
    (spines : T.M.ncard ≤ b) (src : SourceData r M V L q) (hk : 0 < k) 
    (rows : NativeRows L M) (v : Fin (m k)) :
    ∃ Y, Realized pr.bounded v L (M v) (rows v) q b Y := by
  let F := change G J r.R u.R
  have ready := readyOfTiling (src.rings v) (src.paired v) (src.sub v) (src.away v) (src.tiling v)
  have hq := src.price
  unfold Lax610153.RowAccounting.size at hq
  have old : layerRows (M v) (V v) ≤ totalRows M V := by
    unfold totalRows
    exact Finset.single_le_sum (f:=fun i => layerRows (M i) (V i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  obtain ⟨book⟩ := src.books

  obtain ⟨hs,top,hm⟩ := sBounds hk
  let make := fun D (div : Division (M v).rings F D) (why : Classified F D) =>
    (fittedSplit (rows v) (src.rings v).regular div why).choose
  obtain ⟨D,div,why,W,newReady,til,price⟩ :=
    splitBound (q:=q) step pr ready (pathCap (v:=v) (src.read v) src.history)
      (ringCap (v:=v) (src.read v) book src.history)
      hs top (Nat.le_refl _) hm (by omega) (by omega) spines make
  let Z := make D div why
  have fit : Fitted (rows v) div Z :=
    (fittedSplit (rows v) (src.rings v).regular div why).choose_spec
  have pair := moved_matching pr.bounded.transfer r.pairs
  have used (x y : Tick) (h : allPairs (Z.next (M v)) x y) : priorMate r F x = some y := by
    apply (lookup_iff pair.matching x y).mpr
    have legacy : allPairs (transported (M v) F D) x y := by
      rcases h with ⟨a,c,ax,cy,e⟩|ring
      · exact .inl ⟨a,c,ax,cy,Z.sub _ e⟩
      · exact .inr ring
    obtain ⟨a,c,ax,cy,e⟩ := projectAll div pr.bounded.transfer x y legacy
    refine ⟨a,c,ax,cy,?_⟩
    rcases e with e|⟨C,hC,e⟩
    · exact src.sub v _ _ e
    · exact (src.rings v).sub C hC a c e
  obtain ⟨Y,hY⟩ := assemble (n:=allowance k q b) newReady til
    (fun x y h => used x y (.inl h)) (fun C hc x y h => used x y (.inr ⟨C,hc,h⟩)) price

  exact ⟨sealLayer pr.bounded (L:=L) (rows v) div Z Y,hY.cover,hY.unique,
    fun _ hw => sealedLift pr.bounded (L:=L) (rows v) div Z fit ready (src.read v) hY hw,
    hY.count.trans price,hY.rows.trans price,D,Z,div,why,fit,hY.away,
    pairs pr.bounded (L:=L) (rows v) div Z hY,hY.path,W,til,price⟩

theorem sumPerVersion {I : Type} (l : List I) (f : I → ℕ) (a : ℕ)
    (h : ∀ i, f i ≤ a) : (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ a]
    exact Nat.add_le_add (h i) ih


end MISR.Integration.Destination.Native
