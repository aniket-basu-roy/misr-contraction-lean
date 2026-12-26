module
public import SewArrival
public import Lax610153Proofs.MateRound
public import Lax610153Proofs.RestoreTiling
@[expose] public section

/-! Charge the overlay only to present departures and occupied centers.
No arc of the ambient presentation is used as a subdivision event. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Rings onRing)
open Lax610153.Strips (Tiling)
open Lax610153.BandMaps Lax610153.Paths

variable {B : Cell} {A : Source B} {m s k z : ℕ} {r : Record A m s}
    {P : Lax610153.Walks.System} {R : Set (Cycle s)}

private theorem transfer_stop {F : Set (Set Tick)} (cover : ⋃₀ F = dom P)
    {x y : Tick} (same : ∀ I ∈ F, x ∈ I ↔ y ∈ I) : stop P x ↔ stop P y := by
  have eq : x ∈ dom P ↔ y ∈ dom P := by
    rw [← cover]
    constructor
    · rintro ⟨I,h,hx⟩
      exact ⟨I,h,(same I h).mp hx⟩
    · rintro ⟨I,h,hy⟩
      exact ⟨I,h,(same I h).mpr hy⟩
  exact ⟨fun a b h => (eq.mpr ⟨b,h⟩).elim (fun t ht => a t ht),
    fun a b h => (eq.mp ⟨b,h⟩).elim (fun t ht => a t ht)⟩

/-- The end overlay tests both copies of every band. The arrival witnesses
identify all targets because the final relation is a matching. -/
theorem overlay_charts (pair : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (price : arrivalCost P z) (rings : Rings r R) (cap : ∀ C ∈ R, C.len ≤ k)
    (avoid : ∀ x y, P x y → ¬onRing R x) :
    ∃ G, Charts {x ∈ states r | ¬onRing R x} P G ∧
      G.ncard ≤ 24*(z+2*(R.ncard*k))+6*A.U.ncard := by
  obtain ⟨F,finite,count,band,cover,arrive⟩ := price
  obtain ⟨H,hfinite,hcount,hband,hcover⟩ := ring_bands rings cap
  have basic (I) (hI : I ∈ F ∪ H) : Band I ∧ I ⊆ states r := by
    rcases hI with h|h
    · refine ⟨band I h,fun x hx => ?_⟩
      have e : x ∈ dom P := cover ▸ Set.mem_sUnion_of_mem hx h
      obtain ⟨y,xy⟩ := e
      exact pair_inside r x y (sub x y xy)
    · exact hband I h
  obtain ⟨G,split,size,test⟩ := MateRound.end_overlay r _ (finite.union hfinite) basic
  let K := {I ∈ G | ∀ x ∈ I, ¬onRing R x}
  have inc : K ⊆ G := fun _ h => h.1
  have union : ⋃₀ K = {x ∈ states r | ¬onRing R x} := by
    ext x
    constructor
    · rintro ⟨I,h,hx⟩
      exact ⟨split.union ▸ Set.mem_sUnion_of_mem hx h.1,h.2 x hx⟩
    · rintro ⟨hx,out⟩
      obtain ⟨I,h,hx⟩ := Set.mem_sUnion.mp (split.union.symm ▸ hx)
      refine ⟨I,⟨h,fun y hy hR => out ?_⟩,hx⟩
      have : y ∈ ⋃₀ H := by rw [hcover]; exact hR
      obtain ⟨J,hJ,yJ⟩ := Set.mem_sUnion.mp this
      have xJ := (test x y ⟨I,h,hx,hy⟩ J (.inr hJ)).1.mpr yJ
      exact (show x ∈ {x | onRing R x} by rw [← hcover]; exact Set.mem_sUnion_of_mem xJ hJ)
  refine ⟨K,⟨⟨⟨split.finite.subset inc,fun I hI => split.band I hI.1,
    fun _ hi _ hj ne => split.apart hi.1 hj.1 ne⟩,union⟩,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun I h x hx y hy => transfer_stop cover
      (fun J hJ => (test x y ⟨I,h.1,hx,hy⟩ J (.inl hJ)).2)
  · exact fun I h x hx y hy => transfer_stop cover
      (fun J hJ => (test x y ⟨I,h.1,hx,hy⟩ J (.inl hJ)).1)
  · intro I h x hx y hy u v xu yv
    have : x ∈ ⋃₀ F := by rw [cover]; exact ⟨u,xu⟩
    obtain ⟨J,hJ,xJ⟩ := Set.mem_sUnion.mp this
    have yJ := (test x y ⟨I,h.1,hx,hy⟩ J (.inl hJ)).1.mp xJ
    obtain ⟨u',v',e,f,same⟩ := arrive J hJ x xJ y yJ
    rw [pair.matching.1 _ _ _ xu e,pair.matching.1 _ _ _ yv f]
    exact same
  · exact fun x y xy => ⟨pair_inside r x y (sub x y xy),avoid x y xy⟩
  · exact fun _ h => h
  · have := Set.ncard_union_le F H
    exact (Set.ncard_le_ncard inc split.finite).trans (size.trans (by omega))

theorem overlay_tile (pair : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (price : arrivalCost P z) (rings : Rings r R) (cap : ∀ C ∈ R, C.len ≤ k)
    (avoid : ∀ x y, P x y → ¬onRing R x) (few : short P k) :
    ∃ U, Tiling {x ∈ states r | ¬onRing R x} P U ∧
      U.ncard ≤ (k+1)*(24*(z+2*(R.ncard*k))+6*A.U.ncard) := by
  obtain ⟨G,charts,count⟩ := overlay_charts pair sub price rings cap avoid
  obtain ⟨Q,split,size,windows⟩ := forward_windows r pair sub charts k
  obtain ⟨U,tile,lists,_,_⟩ := strips_from_windows pair charts
    (fun x y e => arc_separate r x y (sub x y e)) few split windows
  exact ⟨U,tile,lists.trans (size.trans (Nat.mul_le_mul_left _ count))⟩

end MISR.Integration.Destination.Native.Render
