module
public import ResPairs
@[expose] public section

/-! One destination layer for each version, with the original size bound. -/

namespace MISR.Integration.Destination.Native.Reseal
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


structure Input (r : Record A (m k) (s k)) (M : Fin (m k) → Family (s k))
    (V : Fin (m k) → Paths) (L : ℕ → Space n mate) (q : ℕ) : Prop where
  rings : ∀ v, Lax610153.StripFamily.Rings r (M v).rings
  paired : ∀ v, Paired (M v).path
  sub : ∀ v x y, (M v).path x y → r.P x y
  away : ∀ v x y, (M v).path x y → ¬onRing (M v).rings x
  tiling : rendered r M V
  read : ∀ v, Reads L v.val (M v)
  cap : ∀ v, ∀ C ∈ (M v).rings, C.len ≤ 2^(m k)
  history : Staggered (Set Cell) ℝ (m k) (oldOffers L)
  price : Lax610153.RowAccounting.size r M V ≤ q


abbrev Charts (M : Fin (m k) → Family (s k)) :=
  ∀ v : Fin (m k), Atlas (m k) v.val (M v)

theorem prepare (src : SourceData r M V L q) (a : NativeRows L M)
    (mt : ∀ v, MountedRows (a v)) :
    Input r M V L q ∧ ∃ charts : Charts M, ∀ v, Installed (charts v) (L v.val) := by
  obtain ⟨books⟩ := src.books
  refine ⟨⟨src.rings,src.paired,src.sub,src.away,src.tiling,src.read,
    fun v => ringCap (v:=v) (src.read v) books src.history,src.history,src.price⟩,?_⟩
  let charts : Charts M := fun v C hc =>
    Chart.initial (a v C hc) (mt v C hc).some ((src.rings v).regular C hc)
  exact ⟨charts,fun v C hc => Chart.initialAvailable _ _ _⟩

structure Realized (h : Bounded G H J K r.R u.R)
    (v : Fin (m k)) (L : ℕ → Space n mate) (N₀ : Family (s k))
    (rows : Atlas (m k) v.val N₀) (q b : ℕ)
    (Y : Space (capacity k q b) (priorMate r (change G J r.R u.R))) : Prop where
  cover : ∀ x : Tick, Y.covered x.1 ↔ x ∈ states u
  unique : Owns Y (states u)
  lift : ∀ w, Y.offer w → ∃ t, Carries (fromChange h).send t w ∧ (L v.val).offer t
  count : Plan.Round.size Y ≤ allowance k q b
  rowsBound : rowsAt Y ≤ allowance k q b
  source : let F := change G J r.R u.R
           ∃ D, ∃ Z : Split F D, ∃ div : Division N₀.rings F D, Classified F D ∧ Fits rows div Z ∧
             (∀ x, ¬onRing (frozen F D) x → Y.pathOnly x.1) ∧
             (∀ x y, Y.offer [(x,y)] ↔ allPairs (Z.next N₀) x y) ∧
             (∀ x y, moved F (Z.rel N₀) x y ↔ Y.Primitive x y ∧ Y.pathOnly x.1) ∧
             ∃ W, Tiling {x ∈ states u | ¬onRing (frozen F D) x} (moved F (Z.rel N₀)) W ∧
               layerRows (Z.next N₀) W ≤ allowance k q b ∧
               Ready u (Z.next N₀) (2 * layerRows (Z.next N₀) W) ∧
               (∀ C ∈ (Z.next N₀).rings, C.len ≤ 2^(m k)) ∧
               (∀ p, ∀ hp : p ∈ D, ∀ live : saved F p,
                 FullSlot ((rows _ (div.parent p hp)).panel h (div.whole p hp) live) Y) ∧
               ∃ atlas : Atlas (m k) v.val (Z.next N₀), Installed atlas Y ∧
                 (∀ C hc, FullSlot (atlas C hc) Y)

theorem buildOne (step : GeometricStep S t d G T H J K) (pr : Progress w t G H J K r u)
    (spines : T.M.ncard ≤ b) (src : Input r M V L q) (hk : 0 < k) 
    (rows : Charts M)
    (inst : ∀ v, Installed (rows v) (L v.val))
    (make : ∀ (v : Fin (m k)) {D : Set (Slice (s k))}
      (div : Division (M v).rings (change G J r.R u.R) D),
      Classified (change G J r.R u.R) D → ∃ Z, Fits (rows v) div Z)
    (v : Fin (m k)) :
    ∃ Y, Realized pr.bounded v L (M v) (rows v) q b Y := by
  let F := change G J r.R u.R
  have ready := readyOfTiling (src.rings v) (src.paired v) (src.sub v) (src.away v) (src.tiling v)
  have hq := src.price
  unfold Lax610153.RowAccounting.size at hq
  have old : layerRows (M v) (V v) ≤ totalRows M V := by
    unfold totalRows
    exact Finset.single_le_sum (f:=fun i => layerRows (M i) (V i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)


  obtain ⟨hs,top,hm⟩ := sBounds hk
  let chooseSplit := fun D (div : Division (M v).rings F D) (why : Classified F D) =>
    (make v div why).choose
  obtain ⟨D,div,why,W,newReady,til,price⟩ :=
    splitBound (q:=q) step pr ready (pathCap (v:=v) (src.read v) src.history)
      (src.cap v)
      hs top (Nat.le_refl _) hm (by omega) (by omega) spines chooseSplit
  let Z := chooseSplit D div why
  have fit : Fits (rows v) div Z :=
    (make v div why).choose_spec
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

  have lens : ∀ C ∈ (Z.next (M v)).rings, C.len ≤ 2^(m k) := by
    rintro _ ⟨p,⟨hp,_⟩,rfl⟩
    exact src.cap v p.1 (div.parent _ hp)
  exact ⟨reload pr.bounded div (rows v) Y,hY.cover,hY.unique,
    fun _ hw => layerLift pr.bounded div Z ready (src.read v) (rows v) fit (inst v) hY hw,
    hY.count.trans price,hY.rows.trans price,D,Z,div,why,fit,hY.away,
    pairs pr.bounded div Z ready (rows v) hY,hY.path,W,til,price,newReady,lens,
    storage pr.bounded div Z ready (rows v) hY,nextAtlas pr.bounded div Z ready (rows v) hY⟩

end MISR.Integration.Destination.Native.Reseal
