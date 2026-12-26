module
public import Present
public import Thin
public import ImprovedRows
public import Lax610153Proofs.TrailCharge
@[expose] public section

/-! The strengthened theorem is conditional on GeometricConstruction. -/
namespace MISR.Integration
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Spines
open Lax610153.SegmentTrees Lax610153.GroupSweep Lax610153.StripSchedule Lax610153.SegmentDissection
open Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment}
    {T V : Finset ι} {k q b r d e z : ℕ} {v : Fin (m k)}

theorem widenPacked {u w : ℕ} {F : Finset Region}
    (p : Packed B S T u d F) (le : u ≤ w) : Packed B S T w d F := by
  refine ⟨?_,p.connected,p.cover,p.apart,p.located⟩
  intro P hp
  obtain ⟨shape,sides,U,good,ord,dense,exceptions⟩ := p.sweep P hp
  refine ⟨shape,sides.trans le,U,?_,ord,dense,?_⟩
  · intro R hR
    obtain ⟨a,b,c⟩ := good R hR
    exact ⟨a,b,c.trans le⟩
  · intro R hR
    obtain ⟨E,ec,res⟩ := exceptions R hR
    exact ⟨E,ec.trans (Nat.mul_le_mul_right _ le),res⟩

/-- Apply the original stopped-charge theorem at the auxiliary
number of slots. Only one slot has edges. -/
theorem Drawing.sweep_step (p : Drawing B S T k v q b r e) (hk : 0 < k)
    (floor : gap k ≤ e) (input : Free S V B) (sub : V ⊆ T) :
    r ≤ c k*(q+b) ∧ ∃ U ⊆ V, ∃ F : Finset Region, F.card ≤ 2*r ∧
      Packed B S U (K k) e F ∧
      ((c k)^4)^2 * (V.card-U.card) ≤ 2*c k*(e*r) := by
  obtain ⟨growth,h,slots,t,X,j,ok,cap,price,live⟩ := p.presented hk
  obtain ⟨hc,_,gr,one,_,sq,_⟩ := shadow_room hk
  have high : ((c k)^4)^4 ≤ e :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos one)).trans (sq.trans floor)
  obtain ⟨U,small,F,count,pack,a,loss,_,amount⟩ :=
    stopped_charge (k:=t) (X:=X) slots.min (sizes hk).2.1 gr
      (show 4 ≤ c k by omega) slots.price rfl rfl high ok j price input
      (fun i hi => live i (sub hi))
  exact ⟨growth,U,small,F,count.trans (Nat.mul_le_mul_left _ cap),
    widenPacked pack slots.sweep, (Nat.mul_le_mul_left _ loss).trans
      (amount.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)))⟩

theorem Descent.scales (hist : Descent B S T k v d q z) (hk : 0 < k)
    (input : Free S V B) (sub : V ⊆ T) (first : Bool) :
    ScaleChain B S (c k) (K k) (gap k) V first d q z := by
  induction hist generalizing V first with
  | done => exact .done
  | step p tail ih =>
    obtain ⟨growth,U,small,F,count,pack,cost⟩ := p.sweep_step hk (tail.floor hk) input sub
    refine .step small (fun _ => ?_) growth count pack cost
      (ih (free_subset input small) (Finset.Subset.trans small sub) false)
    rw [p.spines]
    exact (Set.ncard_pos (p.level.A.plan.diagram.finite.subset p.level.A.plan.spines.sub)).mpr p.loaded

private theorem frame (size : proper B) (inside : ∀ i ∈ T, points (S i) ⊆ openBox B)
    (hk : 0 < k) (cap : T.card ≤ K k*d) : Packed B S T (K k) d {boxSet B} := by
  have hK : 8 ≤ K k := by
    have hg := (shadow_room hk).2.2.1
    have hz := (Z_large hk).2.1
    exact (show 8 ≤ groupSize k by omega).trans
      ((Nat.le_mul_of_pos_right _ (show 0 < Z k by omega)).trans (Nat.le_pow (by decide : 0 < 4)))
  refine ⟨?_,?_,by simp,?_,?_⟩
  · intro P hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact Thin.frame_sweep size inside (fun _ => Finset.card_filter_le _ _) hK cap
  · intro P hp
    obtain rfl := Finset.mem_singleton.mp hp
    refine ⟨box_open_nonempty size,?_⟩
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  · intro P hp Q hq ne
    exact (ne ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim
  · intro i hi
    refine ⟨boxSet B,Finset.mem_singleton_self _,?_⟩
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact inside i hi

theorem Schedule.scales (data : Schedule B S V k) (hk : 0 < k) (size : proper B)
    (input : Free S V B) : ScaleInput B S V k (c k) (K k) (gap k) := by
  obtain ⟨j,small⟩ := data.choose hk
  obtain ⟨d,q,z,one,cap,price,room,desc⟩ := data.levels j
  have free := free_subset input (data.sub j)
  exact ⟨_,data.sub j,small,d,q,z,one,cap,price,frame size free.inside hk room,
    desc.scales hk free (Finset.Subset.refl _) true⟩

theorem generic_segments (make : GeometricConstruction)
    (k : ℕ) (hk : 2 < k) (ι : Type) (B : Cell) (size : proper B) :
    SegmentBound ι B (1/(64*(k:ℚ))) (budget k) := by
  have pos : 0 < k := by omega
  obtain ⟨_,hc,_,hK,room,scale,large⟩ := shadow_room pos
  apply segment_bound_of_scales (by omega : 1 ≤ k) hc hK room scale large ι B size
  intro S V input
  obtain ⟨schedule⟩ := make k hk ι B size S V input
  exact schedule.scales pos size input

theorem linear_of_construction (make : GeometricConstruction) : LinearSegmentDissection :=
  linear_of_generic (W:=budget) (C:=1057*8712*17) (fun k _ => budget_le k)
    (generic_segments make)

end MISR.Integration
