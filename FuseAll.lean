module
public import SewArrival
public import Fuse
public import RenderLists
@[expose] public section

/-! Assemble a path tiling and the retained centers at the common panel
matching. The new layer stores the original full permissions on every
center. Count nonempty lists, irrespective of the number of padding slots. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Rings onRing)
open Lax610153.Strips (Tiling)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open scoped Classical

open Lax610153.BandMaps (domainCost)
variable {B : Cell} {A : Source B} {n k : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} {r : Record A (m k) (s k)} {e : Tick × Tick} {i : ℕ}
namespace Pieces
variable (f : Pieces L (m k) i (s k))

abbrev Live := {j : Loop L // (f j).C.base.Nonempty}
def ring (a : Live f) := (f a.val).C

def shape : Family (s k) :=
  ⟨fun x y => path L x y ∨ ∃ j, (f j).P x y, Set.range (ring f)⟩

theorem here (a : Live f) (x : Tick) (hit : occupies (ring f a) (ring f a).base x) :
    L.touches a.val.val x := (f a.val).inside x hit

theorem inj : Function.Injective (ring f) := by
  intro a b eq
  obtain ⟨t,d⟩ := a.property
  let x := (ring f a).row 0 t
  have hit : occupies (ring f a) (ring f a).base x :=
    ⟨t,d,0,((f a.val).chart a.property).trace.valid.positive,rfl⟩
  exact Subtype.ext (touch_unique (here f a x hit) (here f b x (by rw [← eq]; exact hit)))

noncomputable def atlas : Reseal.Atlas (m k) i (shape f) :=
  fun C hc => (show ring f (Classical.choose hc) = C from Classical.choose_spec hc) ▸
    (f (Classical.choose hc).val).chart (Classical.choose hc).property

theorem at_ring (a : Live f) (ha : ring f a ∈ (shape f).rings) :
    atlas f _ ha = (f a.val).chart a.property := by
  have aux (u : Live f) (e : ring f u = ring f a) :
      (e ▸ (f u.val).chart u.property : Reseal.Chart (m k) i (ring f a)) =
        (f a.val).chart a.property := by
    obtain rfl := inj f e
    rfl
  exact aux (Classical.choose ha) (Classical.choose_spec ha)

theorem installed : Reseal.Installed (atlas f) L := by
  rintro _ ⟨a,rfl⟩
  erw [at_ring f a]
  exact (f a.val).available _

theorem safe (h : Kept L f e) : Global.Safe (atlas f) e := by
  rcases h with p | ⟨j,p | ⟨live,g,ok⟩⟩
  · exact .inl (.inl p)
  · exact .inl (.inr ⟨j,p⟩)
  let a : Live f := ⟨j,live⟩
  refine .inr ⟨ring f a,⟨a,rfl⟩,g,?_⟩
  erw [at_ring f a]
  exact ok

theorem rings (own : Owns L (states r)) (sound : Sound L r) : Rings r (shape f).rings := by
  refine ⟨Set.finite_range _,?_,?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact ((f j.val).chart j.property).trace.valid
  · rintro _ ⟨j,rfl⟩ a ha u hu
    apply (coverage own _).mp
    exact ⟨_,here f j _ ⟨u,hu,a,ha,rfl⟩⟩
  · rintro _ ⟨j,rfl⟩ x y edge
    exact sound x y ((f j.val).available j.property _ (((f j.val).chart j.property).full_one edge))
  · rintro _ ⟨j,rfl⟩ _ ⟨l,rfl⟩ x h g
    exact congrArg (ring f) (Subtype.ext (touch_unique (here f j _ h) (here f l _ g)))

theorem away : ∀ x y, (shape f).path x y → ¬onRing (shape f).rings x := by
  rintro x y edge ⟨_,⟨j,rfl⟩,hit⟩
  have t := here f j x hit
  rcases edge with p | ⟨a,p⟩
  · exact path_off_loop (j:=j.val) (path_read p).2 t
  have eq := touch_unique (a:=a) (b:=j.val) ((f a).touch _ _ p) t
  subst a
  exact (f j.val).apart _ _ p hit

theorem rev : ∀ x y, (shape f).path x y → (shape f).path y x := by
  rintro x y (p | ⟨j,p⟩)
  · exact .inl (path_reverse p)
  · exact .inr ⟨j,(f j).reverse _ _ p⟩

theorem lift : ∀ w : Word Tick, Switches flip w →
    (∀ e ∈ w, (shape f).path e.1 e.2) → L.offer w := by
  let R : Option (Loop L) → Lax610153.Walks.System
    | none => path L
    | some j => (f j).P
  apply join_lift R
  · rintro x y (p | ⟨j,p⟩)
    · exact ⟨none,p⟩
    · exact ⟨some j,p⟩
  · rintro (_|j) (_|l) x y _ w p q rfl
    · rfl
    · exact (path_off_loop (j:=l) (x:=y) (path_read (path_reverse p)).2
        ((f l).touch (flip y) w q)).elim
    · exact (path_off_loop (j:=j) (x:=y) (path_read q).2
        ((f j).touch _ _ ((f j).reverse _ _ p))).elim
    · exact congrArg some (touch_unique (a:=j) (b:=l) (x:=y)
        ((f j).touch _ _ ((f j).reverse _ _ p)) ((f l).touch (flip y) w q))
  · rintro (_|j)
    · exact path_lift L
    · exact (f j).lift

theorem loops_le (L : Space n mate) : Nat.card (Loop L) ≤ Plan.Round.size L := by
  let lists := liveIndices (fun j => (L.rows j).dom)
  let cyc := {j : Fin n | (∃ t, (L.rows j).dom t) ∧ (L.rows j).cyclic = true}
  have sub : cyc ⊆ (lists.toFinset : Set (Fin n)) :=
    fun j h => List.mem_toFinset.mpr ((mem_liveIndices _ _).mpr h.1)
  have nd : lists.Nodup := (List.nodup_finRange _).filter _
  change Nat.card cyc ≤ _
  rw [Nat.card_coe_set_eq]
  apply (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans_eq
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  rfl

theorem count : (shape f).rings.ncard ≤ Plan.Round.size L := by
  change (Set.range (ring f)).ncard ≤ _
  rw [Set.ncard_range_of_injective (inj f)]
  exact (Nat.card_le_card_of_injective (fun a : Live f => a.val) Subtype.val_injective).trans
    (loops_le L)

end Pieces
end MISR.Integration.Destination.Native.Render
