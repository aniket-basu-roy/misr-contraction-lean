module
public import DestinationPermissions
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

open Lax610153.Intervals (added)
variable {M : Fin (m k) → Family (s k)} {V : Fin (m k) → Paths}

variable {D : Fin (m k) → Set (Slice (s k))} {W : Fin (m k) → Paths}
    {Y : ℕ → Space (capacity k q b) (priorMate r (change G J r.R u.R))}
    (h : Bounded G H J K r.R u.R) (src : SourceData r M V L q)
    (rows : NativeRows L M)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y)

include src in
/-- No alignment or source permission assumption on the moving blocks is
needed for a concrete destination path containing any newly exposed edge. -/
theorem newlyExposedPath (v : Fin (m k)) {a : Word Tick}
    (path : (Y v.val).pathOffer a) (new : ∃ e ∈ a,
      ¬ moved (change G J r.R u.R) (protectedPairs (M v)) e.1 e.2) :
    openedOffers h rows (fun j => (out.outputs j).division) v.val a := by
  have ready := readyOfTiling (src.rings v) (src.paired v) (src.sub v)
    (src.away v) (src.tiling v)
  obtain ⟨sw,edges⟩ := (Y v.val).path_read path
  let F := change G J r.R u.R
  have graph : Through F (active (M v) F (D v)) a := by
    refine ⟨sw,?_⟩
    intro f hf
    exact ((out.outputs v).exactLayer.path _ _).mpr ⟨(edges f hf).1,(edges f hf).2.1⟩
  obtain ⟨e,he,missing⟩ := new
  rcases splitActive h ready (out.outputs v).division graph with old|⟨p,hp,g⟩
  · obtain ⟨x,y,ax,ay,edge⟩ := old.2 e he
    exact (missing ⟨x,y,ax,ay,.inl edge⟩).elim
  · exact exposedOffers h rows (fun j => (out.outputs j).division)
      (fun j => (out.outputs j).output.classified) v hp (g.2 e he) missing g

include src rows out in
theorem newEdgeLocalLift :
    LocalLift (m k) (fromChange h).send (oldOffers L) (fun j a =>
      (Y j).pathOffer a ∧ ∃ v : Fin (m k), v.val = j ∧ ∃ e ∈ a,
        ¬ moved (change G J r.R u.R) (protectedPairs (M v)) e.1 e.2) := by
  rintro _ _ a pos ⟨path,v,rfl,ne⟩
  exact openedLocalLift h rows (fun j => (out.outputs j).division)
    v.val v.isLt a pos (newlyExposedPath h src rows out v path ne)

/-- Only the cyclic-word table changes. The same pending intervals, free
ports, and ownership witnesses work without a second subdivision. -/
def rephasePending (h : Bounded G H J K r.R u.R) (rows : NativeRows L M)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y)
    (P : PendingSet (added G H K) Y (m k) (fresh G H K u.R)) :
    PendingSet (added G H K) (rephase h rows out) (m k) (fresh G H K u.R) where
  ids := P.ids
  nodup := P.nodup
  all := P.all
  count := P.count
  pending a := ⟨(P.pending a).pair,(P.pending a).free,(P.pending a).covered,(P.pending a).path⟩
  span := P.span
  full := P.full
  matching := P.matching
  graph := P.graph

include src in
/-- An upstream step supplies the division and the layer. All opened offers,
the lifted exposed paths, and the checked language refer to this single
construction. The stronger conclusion for ordinary path lists states its
additional clock requirement separately. -/
theorem destinationWithLift (step : GeometricStep S t d G T H J K)
    (pr : Progress w t G H J K r u) (spines : T.M.ncard ≤ b) (hk : 0 < k)
    (rows : NativeRows L M) :
    ∃ D W Y, ∃ out : Simultaneous r u (change G J r.R u.R) M q b D W Y,
      let F := change G J r.R u.R
      let Z := rephase pr.bounded rows out
      LocalLift (m k) (fromChange pr.bounded).send (oldOffers L)
        (openedOffers pr.bounded rows (fun v => (out.outputs v).division)) ∧
      LocalLift (m k) (fromChange pr.bounded).send (oldOffers L) (checked pr.bounded rows out) ∧
      LocalLift (m k) (fromChange pr.bounded).send (oldOffers L) (fun j a =>
        (Y j).pathOffer a ∧ ∃ v : Fin (m k), v.val = j ∧ ∃ e ∈ a,
          ¬ moved F (protectedPairs (M v)) e.1 e.2) ∧
      (ClockAlignment rows →
        LocalLift (m k) (fromChange pr.bounded).send (oldOffers L) (oldOffers Z)) ∧
      (∀ v : Fin (m k), Owns (Z v.val) (states u)) ∧
      (∀ v : Fin (m k), ∀ x y, (Z v.val).offer [(x,y)] ↔
        moved F (protectedPairs (M v)) x y ∨
          ∃ p ∈ openedSet F (D v), moved F (piece p) x y) ∧
      ∃ P : PendingSet (added G H K) Z (m k) (fresh G H K u.R),
        P.ids.length ≤ (meetings G H).ncard ∧
        previousSize T + u.D.ncard + Plan.Round.total (m k) Z + P.ids.length
          ≤ 2^(30*m k)*(q+b) ∧
        previousSize T + u.D.ncard + primitiveRows (m k) Z + P.ids.length
          ≤ 2^(30*m k)*(q+b) := by
  obtain ⟨D,W,Y,out,P,small,total,price⟩ := destination step pr spines src hk
  exact ⟨D,W,Y,out,openedLocalLift pr.bounded rows (fun v => (out.outputs v).division),
    checkedLocalLift pr.bounded src rows out,newEdgeLocalLift pr.bounded src rows out,
    destinationLocalLift pr.bounded src rows out,out.unique,
    fun v x y => (rephasePair pr.bounded rows out v (x,y)).trans ((out.outputs v).pairs x y),
    rephasePending pr.bounded rows out P,small,total,price⟩

end MISR.Integration.Destination
