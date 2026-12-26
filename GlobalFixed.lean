module
public import ResTransfer
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Predecessor Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone)
open Birth (Change Stamps CarriesEdge)
variable {s m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {A C : Cycle s} {T U : Change} {F : Lax610153.Walks.System}
    {X W : Set ℝ} {fs : List Change} {x y : Tick} {e f : Tick × Tick}
    {u v w : Word Tick}
variable {B : Cell} {src : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family src N} {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} (bd : Bounded G H J K R V)

/-- Any edge inside the fiber of a fixed point can stay protected. Its
opening, if any, comes from a broken row. -/
def Stationary (C : Cycle s) (e : Tick × Tick) : Prop :=
  ∃ z ∈ time '' C.base, C.h z = z ∧ edges C (part C {z}) e.1 e.2

def Chart.retain (c : Chart m i C) (e : Tick × Tick) : Prop :=
  c.authorized e ∨ Stationary C e

theorem Stationary.guard_edge (h : Stationary C e) : guard C e.1 e.2 := by
  obtain ⟨z,hz,fix,edge⟩ := h
  exact ⟨z,hz,by rw [block,if_pos fix]; exact edge⟩

theorem fixed_gap {D : Set (Slice s)} (why : Classified F D)
    (o : (C,W) ∈ openedSet F D) {z : ℝ} (zw : z ∈ W) (fix : C.h z = z) :
    Gap F (C,W) := by
  rcases why (C,W) o with ⟨t,_,mv,shape⟩ | gap
  · change W = block C.h C.num s C.shift t at shape
    have eq := (block_partition_at (h:=C.h) (n:=C.num) C.shift t).2 z (shape ▸ zw)
    have same : t ∈ block C.h C.num s C.shift z := eq ▸ (block_partition_at C.shift t).1
    rw [block,if_pos fix,Set.mem_singleton_iff] at same
    subst t
    exact (mv fix).elim
  · exact gap

theorem fixed_image (reg : Regular C) (whole : wholePart C W)
    (live : saved (change G J R V) (C,W)) {z : ℝ} (zw : z ∈ W) (fix : C.h z = z)
    (edge : edges C (part C {z}) e.1 e.2)
    (sent : Sent (fromChange bd).send e f) :
    Stationary (transport C W (change G J R V)) f := by
  have t := (History.panel bd (.first reg) whole live).trace
  have hx : z ∈ time '' (transport C W (change G J R V)).base := by
    obtain ⟨a,ha,eq⟩ := whole.2.2.1 zw
    exact ⟨a,⟨ha,show time a ∈ W from eq.symm ▸ zw⟩,eq⟩
  refine ⟨z,hx,fix,t.fwd_edge (e:=e) (Set.singleton_subset_iff.mpr hx) edge ?_⟩
  exact sent

end MISR.Integration.Destination.Native.Reseal
