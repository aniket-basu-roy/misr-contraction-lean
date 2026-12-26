module
public import ResChart
public import IntactCoord
@[expose] public section

/-! The original coordinate interval, reading and inverse persist through an
arbitrary chain of intact transfers, even when the current window is smaller
than all previous windows. -/
namespace MISR.Integration.Destination.Native.Reseal.Chart
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Intact

variable {s m i : ℕ} {C : Cycle s} {W : Set ℝ} (c : Chart m i C)

noncomputable abbrev address := addr c.row c.trace.start
noncomputable abbrev timeAt := backTime c.row c.trace.start

theorem address_interval (whole : wholePart C W) :
    (c.row.coord '' part C W).OrdConnected ∧
    Set.BijOn c.address W (c.row.coord '' part C W) ∧
    Set.BijOn c.timeAt (c.row.coord '' part C W) W ∧
    (∀ t ∈ W, c.timeAt (c.address t) = t) ∧
    (∀ u ∈ c.row.coord '' part C W, c.address (c.timeAt u) = u) := by
  rw [c.trace.part_eq whole.2.2.1]
  exact ⟨coord_interval c.row c.trace.start (c.trace.domain whole),
    round_trip c.row c.trace.start (c.trace.domain whole)⟩

theorem address_orientation (whole : wholePart C W) :
    (StrictMonoOn c.address W ∧ StrictMonoOn c.timeAt (c.row.coord '' part C W)) ∨
    (StrictAntiOn c.address W ∧ StrictAntiOn c.timeAt (c.row.coord '' part C W)) := by
  rw [c.trace.part_eq whole.2.2.1]
  exact address_order c.row c.trace.start (c.trace.domain whole)

theorem address_return (whole : wholePart C W) {x y : ℝ} (hx : x ∈ W) (hy : y ∈ W) :
    c.timeAt (c.address y) = C.h (c.timeAt (c.address x)) ↔ y = c.root.h x := by
  have l := (c.address_interval whole).2.2.2.1
  rw [l _ hy,l _ hx,c.trace.h]

theorem addressed_ports {x : Tick} (hx : x ∈ C.base) {j : ℕ} (hj : j < C.len) :
    let u := (c.layer.rows c.row.slot).entry (c.address (time x)) j
    c.tr.send u = some (other (C.row j x)) ∧
    c.tr.send (flip u) = some (C.row j x) := by
  dsimp only [address,addr]
  rw [base_of_time c.trace.start (c.trace.sub hx),
    c.row.row _ (c.trace.sub hx) j (hj.trans_eq c.trace.len),
    show flip (other (c.root.row j x)) = c.root.row j x from twice _]
  exact (c.trace.ports _ hj x hx).symm

theorem addressed_edge (sub : W ⊆ time '' C.base) {e f : Tick × Tick}
    (sent : Sent c.tr.send e f) :
    edges C (part C W) f.1 f.2 ↔ edges c.root (part c.root W) e.1 e.2 := by
  refine ⟨?_,fun h => c.trace.fwd_edge sub h sent⟩
  intro h
  obtain ⟨x,y,p,old⟩ := c.trace.back_edge h
  have eq : (x,y) = e := sent_unique old sent
  exact eq ▸ p

open Lax610153.Returns Lax610153Proofs

/-- Protected edges survive exactly when their first port still belongs
to the current base. No cut, alignment, or actualness premise is needed. -/
theorem addressed_guard {e f : Tick × Tick} (sent : Sent c.tr.send e f) :
    guard C f.1 f.2 ↔ guard c.root e.1 e.2 ∧ occupies c.root C.base e.1 := by
  have r := c.trace
  constructor
  · rintro ⟨z,hz,edge⟩
    have sub := r.valid.blocks z hz
    have a := (c.addressed_edge sub sent).mp edge
    have pos := edge_position a
    rw [← r.part_eq sub] at pos
    refine ⟨⟨z,Set.image_mono r.sub hz,?_⟩,?_⟩
    · rw [← r.h,← r.num,← r.shift]
      exact a
    · obtain ⟨x,hx,i,hi,eq⟩ := pos
      exact ⟨x,hx.1,i,hi,eq⟩
  · rintro ⟨⟨z,_,edge⟩,x,hx,i,hi,eq⟩
    obtain ⟨y,hy,j,hj,ey⟩ := edge_position edge
    obtain ⟨_,rfl⟩ := r.start.unique _ hi _ hj _ (r.sub hx) _ hy.1 (eq.trans ey.symm)
    have hz : time x ∈ time '' C.base := ⟨x,hx,rfl⟩
    refine ⟨time x,hz,(c.addressed_edge (r.valid.blocks _ hz) sent).mpr ?_⟩
    have same := (block_partition_at (h:=c.root.h) (n:=c.root.num) c.root.shift z).2 _ hy.2
    rw [r.h,r.num,r.shift,← same]
    exact edge

end MISR.Integration.Destination.Native.Reseal.Chart
