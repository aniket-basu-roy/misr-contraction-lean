module
public import ResResult
@[expose] public section

/-! Allow a single expansion of the final lists after the last contraction.
The charge does not recur at each round. -/
namespace MISR.Integration.Global
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153.CyclicStrip
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer Lax610153.Update
open Lax610153.Intervals (added)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}

private theorem padded17 (hk : 0 < k) {n x z y w : ℕ}
    (row : y ≤ 2^(16*m k)*n) (base : x + z ≤ 90000*n) (panels : w ≤ x) :
    x + 3*m k*w + y + z ≤ 2^(17*m k)*n := by
  have hm : 1024 ≤ m k := by unfold m; omega
  have coeff : (1 + 3*m k) * 90000 ≤ 2^(16*m k) := by
    have small : 1 + 3*m k ≤ 4 * 2^(m k) := by
      have a : m k < 2^(m k) := Nat.lt_two_pow_self
      omega
    calc
      _ ≤ (4 * 2^(m k)) * 90000 := Nat.mul_le_mul_right _ small
      _ = (4*90000) * 2^(m k) := by ac_rfl
      _ ≤ 2^19 * 2^(m k) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have bigger := (Nat.mul_le_mul_left (1+3*m k) base).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n coeff :
      (1 + 3*m k)*(90000*n) ≤ 2^(16*m k)*n)
  rw [Nat.add_mul,Nat.one_mul] at bigger
  have minor := Nat.mul_le_mul_left (3*m k) (panels.trans (Nat.le_add_right x z))
  have room : 2^(16*m k) + 2^(16*m k) ≤ 2^(17*m k) := by
    rw [← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := Nat.mul_le_mul_right n room
  rw [Nat.add_mul] at cap
  omega

namespace Landing
variable {D : FrameData h} (A : Landing D t e)

theorem tightBroad (hk : 0 < k) :
    pad t + m k * Destination.allowance k D.size t.A.M.ncard + A.P.ids.length ≤
      2^(17 * m k) * (D.size + t.A.M.ncard) := by
  have hq := D.source.price
  unfold Lax610153.RowAccounting.size at hq
  have pt := A.pr.count
  have st := A.step.count
  have c := A.count
  have low : t.A.U.ncard ≤ previousSize t.A := Nat.le_add_right _ _
  refine padded17 hk ?_ ?_ (low.trans (Nat.le_add_right _ _))
  · exact allowance_sum k D.size t.A.M.ncard
  · omega

theorem tightAllowance (hk : 0 < k) :
    pad t + Plan.Round.total (m k) A.Y + A.P.ids.length ≤
      2^(17 * m k) * (D.size + t.A.M.ncard) := by
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _) (A.tightBroad hk)
  unfold Plan.Round.total
  have b := sumPerVersion (List.finRange (m k)) (fun v => Plan.Round.size (A.Y v.val))
      (Destination.allowance k D.size t.A.M.ncard) (fun v => (A.out v).count)
  rw [List.length_finRange] at b
  exact b


end Landing
end MISR.Integration.Global

namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open Destination Destination.Native Destination.Native.Render Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}
    {D : FrameData h} {A : Landing D t e}

structure RenderedWork (adv : Advance g MateRound.neutralPolicy h e t)
    (I : A.Images) (F : Stage t) where
  lists : ℕ → ℕ
  pending : ℕ → ℕ
  initial : lists 0 ≤ Plan.Round.total (m k) A.Y
  atoms : pending 0 ≤ A.P.ids.length
  steps : ∀ j, j < rounds (m k) →
    Counts (m k) (lists j) (pending j) (lists (j+1)) (pending (j+1))
  finalCount : Plan.Round.total (m k) F.L ≤ 2^(13*m k) * lists (rounds (m k))
  stats : RoundStats (m k) (rounds (m k))
  active : stats.pending 0 ≤ Fintype.card A.FreshId
  skipped : Fin (m k) → A.FreshId → Prop
  charge : (∑ v, Election.tally (skipped v)) ≤
    sumLt stats.charged (rounds (m k)) + m k * stats.pending (rounds (m k))
  reserve : A.FreshId → Option (Fin (m k))
  old : ∀ v f, (starting I).kept v f → F.kept v f
  fresh : ∀ i : A.FreshId, ∀ v, ¬ skipped v i → reserve i ≠ some v →
    F.kept v (A.hit adv i).pair


namespace RenderedWork
variable {adv : Advance g MateRound.neutralPolicy h e t}
    {I : A.Images} {F : Stage t} (w : RenderedWork adv I F)

include w in
theorem growth (hk : 0 < k) :
    F.frame.size ≤ c k * (D.size + t.A.M.ncard) := by
  let a := m k
  let b := D.size + t.A.M.ncard
  let N := rounds a
  have hm : 1024 ≤ a := by unfold a m; omega
  have init : pad t + w.lists 0 + w.pending 0 ≤ 2^(17*a) * b :=
    (Nat.add_le_add (Nat.add_le_add_left w.initial _) w.atoms).trans (A.tightAllowance hk)
  have last : pad t + w.lists N + w.pending N ≤ 2^a * (2^(17*a)*b) :=
    (list_growth hm le_rfl _ _ _ w.steps).trans (Nat.mul_le_mul_left _ init)
  have pre : pad t + F.frame.lists ≤ 2^(13*a) * (pad t + w.lists N + w.pending N) := by
    rw [Nat.mul_add,Nat.mul_add]
    exact (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity))
      (F.list_cost.trans w.finalCount)).trans (Nat.le_add_right _ _)
  have base : 2^a ≤ Z k := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (show 0 < a by omega) ((show 0 < a by omega).trans_le (m_le_s k)))
  calc
    F.frame.size ≤ 2^a * (pad t + F.frame.lists) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity)) F.frame.count
    _ ≤ 2^a * (2^(13*a)*(2^a*(2^(17*a)*b))) :=
      Nat.mul_le_mul_left _ (pre.trans (Nat.mul_le_mul_left _ last))
    _ = (2^a)^32 * b := by
      rw [← Nat.mul_assoc (2^a) (2^(17*a)), ← Nat.mul_assoc (2^(13*a)), ← Nat.mul_assoc,
        ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul]
      congr 2
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base 32)

include w in
theorem step {T : Fin (m k) → Finset ι} (hk : 0 < k) (input : Free S V B)
    (loaded : t.A.M.Nonempty) (floor : gap k ≤ e) (incl : ∀ v, T v ⊆ V)
    (ok : ∀ v, ∀ i ∈ T v, D.present v i) : BudgetStep D t e T := by
  let U := fun v => (T v).filter (F.frame.present v)
  have sub : ∀ v, U v ⊆ T v := fun v => Finset.filter_subset _ _
  let skip := fun v => (Finset.univ.filter (w.skipped v)).image Subtype.val
  let exc := fun (i : ι) (v : Fin (m k)) =>
    ∃ z : A.FreshId, z.val = i ∧ w.reserve z = some v
  have one : ∀ i ∈ h.q.free \ t.q.free, ∀ v u, exc i v → exc i u → v = u := by
    rintro i _ v u ⟨z,p,hv⟩ ⟨y,q,hu⟩
    have eq : z = y := Subtype.ext (p.trans q.symm)
    subst y
    exact Option.some.inj (hv.symm.trans hu)
  have paid : Paid T U (h.q.free.card - t.q.free.card) t.A.M.ncard := by
    apply paid_of_causes hk input adv loaded incl sub w.stats
      (w.active.trans A.freshId_count) skip
      ((Finset.sum_le_sum (fun v _ => Finset.card_image_le)).trans w.charge) exc one
    intro v i hi gone
    by_contra! bad
    apply gone
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    rcases ok v i hi with free | ⟨j,x,bar,act,safe⟩
    · by_cases now : i ∈ t.q.free
      · exact .inl now
      have born := Finset.mem_sdiff.mpr ⟨free,now⟩
      obtain ⟨j,f,bar,_,current,_⟩ := A.born adv born bad.2.2
      obtain ⟨z,hz,eq⟩ := A.real_hit adv born bar current
      refine .inr ⟨j,f,bar,current,(F.safe_iff v f).mpr ?_⟩
      rw [← eq]
      refine w.fresh z v (fun h => bad.1 ?_) (fun h => bad.2.1 born ⟨z,hz,h⟩)
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hz⟩
    · have keep : j ∉ discarded t.A := fun no => bad.2.2 ⟨j,no,bar⟩
      obtain ⟨f,current,sent⟩ := act.transfer A.step adv.keeps adv.marks keep A.pr.bounded
      exact .inr ⟨j,f,bar,current,(F.safe_iff v f).mpr
        (w.old v f (starting_preserves I v f (I.save v _ _ safe sent)))⟩
  refine ⟨F.frame,U,w.growth hk,sub,fun _ _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  have d := paid.bound
  have room := Nat.mul_le_mul_right t.A.M.ncard ((reserve_room k).trans floor)
  rw [show 128 * m k = 2 * (64 * m k) by omega, Nat.mul_assoc 2] at room
  omega

end RenderedWork
end MISR.Integration.Global
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}
    {D : FrameData h} {A : Landing D t e} {T : Fin (m k) → Finset ι}

open Destination.Native.Render

def DeferredStep (B : Cell) (S : ι → Segment) (_V : Finset ι) (k : ℕ) : Prop :=
  ∀ {g : Rules ι} {h t : Level S B (m k) (s k)} {e},
    ∀ adv : Advance g MateRound.neutralPolicy h e t, t.A.M.Nonempty → gap k ≤ e →
    Stopped S B g (gap k * e) h.q →
    ∀ (D : FrameData h) (A : Landing D t e), A.Prepared →
      e * t.A.M.ncard < 4 * m k * Fintype.card A.FreshId →
      ∃ I : A.Images, ∃ F : Stage t, Nonempty (RenderedWork adv I F)

theorem DeferredStep.advance (write : DeferredStep B S V k) (hk : 0 < k)
    (input : Free S V B) (adv : Advance g MateRound.neutralPolicy h e t)
    (load : t.A.M.Nonempty) (floor : gap k ≤ e)
    (stop : Stopped S B g (gap k * e) h.q) (incl : ∀ v, T v ⊆ V)
    (ok : ∀ v, ∀ i ∈ T v, D.present v i) : BudgetStep D t e T := by
  obtain ⟨A,p⟩ := Landing.arrive_prepared hk adv load D
  by_cases cheap : 2 * m k * (exposed h t V).card ≤
      14 * (h.q.free.card - t.q.free.card) + e * t.A.M.ncard
  · obtain ⟨I⟩ := A.images
    exact immediate I hk adv incl ok cheap
  have many : e * t.A.M.ncard < 4 * m k * (births h t V).card := by
    apply lt_of_not_ge
    intro few
    exact cheap ((sparse_births input adv load floor few).trans (Nat.le_add_left _ _))

  have hit : e * t.A.M.ncard < 4 * m k * Fintype.card A.FreshId := by
    rw [A.births_eq] at many
    rw [Fintype.card_coe]
    exact many.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left))
  obtain ⟨I,F,⟨w⟩⟩ := write adv load floor stop D A p hit
  exact w.step hk input load floor incl ok

end MISR.Integration.Global

namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.SegmentTrees Lax610153.GroupSweep Lax610153.SegmentDissection
open Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k : ℕ}

theorem DeferredStep.powers (write : DeferredStep B S V k) (hk : 0 < k)
    (input : Free S V B) (g : Rules ι) (n : ℕ)
    (h : Level S B (m k) (s k)) (D : FrameData h) (T : Fin (m k) → Finset ι)
    (incl : ∀ v, T v ⊆ V) (ok : ∀ v, ∀ i ∈ T v, D.present v i)
    (stop : Stopped S B g (gap k ^ (n+1)) h.q)
    (active : 0 < n → h.A.M.Nonempty ∨ ¬Stopped S B g (gap k ^ n) h.q) :
    ∃ U z, (∀ v, U v ⊆ T v) ∧
      z ≤ 2 * h.q.free.card + (gap k ^ (n+1)) * h.A.M.ncard ∧
      2 * loss T U ≤ 14 * h.q.free.card + z ∧
      ∀ v, ∀ R ⊆ U v, ∀ first,
        ScaleChain B S (c k) (K k) (gap k) R first (gap k ^ (n+1)) D.size z := by
  induction n generalizing h D T with
  | zero =>
    refine ⟨T,0,fun _ => Finset.Subset.refl _,Nat.zero_le _,?_,?_⟩
    · simp [loss]
    · rw [pow_one]
      exact fun _ _ _ _ => .done
  | succ n ih =>
    let e := gap k ^ (n+1)
    have floor : gap k ≤ e := Nat.le_pow (Nat.succ_pos _)
    have he : 0 < e := lt_of_lt_of_le (lt_of_lt_of_le (by decide) (gap_lower hk).2) floor
    obtain ⟨hm,hs,_⟩ := sizes hk
    obtain ⟨t,adv⟩ := MateRound.advance_neutral_level
      (by omega : 0 < m k) (by omega : 0 < s k) g h he
    have load := loaded adv he (active (Nat.succ_pos _))
    rw [pow_succ' _ (n+1)] at stop ⊢
    obtain ⟨E,U,growth,sub,live,localCost⟩ := write.advance hk input adv load floor stop incl ok
    have subV : ∀ v, U v ⊆ V := fun v => (sub v).trans (incl v)
    obtain ⟨W,z,sub',price,charge,hist⟩ := ih t E U subV live adv.stop (fun _ => Or.inl load)
    refine ⟨W,e * t.A.M.ncard + z,fun v => (sub' v).trans (sub v),?_,?_,?_⟩
    · have c := carry adv hk
      change z ≤ 2 * t.q.free.card + e * t.A.M.ncard at price
      change _ ≤ 2 * h.q.free.card + (gap k * e) * h.A.M.ncard
      omega
    · rw [loss_add sub sub']
      have price' := Global.advance_spine_charge adv
      omega
    · intro v R smaller first
      have toU := smaller.trans (sub' v)
      obtain ⟨Z,zsub,F,count,pack,cost⟩ := E.sweep v hk floor adv load
        (free_subset input (toU.trans (subV v))) (fun i hi => live v i (toU hi))
      refine .step zsub (fun _ => ?_) growth count pack cost
        (hist v Z (zsub.trans smaller) false)
      exact (Set.ncard_pos (t.A.plan.diagram.finite.subset t.A.plan.spines.sub)).mpr load

theorem DeferredStep.scales (write : DeferredStep B S V k) (hk : 0 < k)
    (size : proper B) (input : Free S V B) :
    ScaleInput B S V k (c k) (K k) (gap k) := by
  let g : Rules ι := fun _ _ => ⟨∅,∅,1,zero_lt_one⟩
  obtain ⟨n,stop,prev⟩ := first_stop S B V g hk
  obtain ⟨_,hs,_⟩ := sizes hk
  obtain ⟨h,start,init⟩ := MateRound.initial_neutral_level size input (m k) (by omega : 0 < s k)
  have floor : gap k ≤ gap k ^ (n+1) := Nat.le_pow (Nat.succ_pos _)
  obtain ⟨q,one,cap,sub0,D,eq,present⟩ := initial_frame hk (gap k ^ (n+1)) start init
  subst q
  obtain ⟨U,z,sub,price,charge,hist⟩ := write.powers hk input g n h D (fun _ => V) sub0 present
    (by rw [start]; exact stop) (fun pos => Or.inr (by rw [start]; exact prev pos))
  simp only [start,init.marks,Set.ncard_empty,Nat.mul_zero,Nat.add_zero] at price charge
  obtain ⟨v,small⟩ := choose hk sub (by omega)
  have hd : 0 < gap k ^ (n+1) := lt_of_lt_of_le (lt_of_lt_of_le (by decide) (gap_lower hk).2) floor
  exact ⟨_,sub v,small,_,_,z,one,cap,price,frame size input hd stop (sub v) hk,
    hist v _ (Finset.Subset.refl _) true⟩

/-- Only the dense freshly assigned case needs a contraction. -/
def DeferredInstallation : Prop :=
  ∀ k, 2 < k → ∀ (ι : Type) (B : Cell), proper B →
    ∀ (S : ι → Segment) (V : Finset ι), Free S V B → DeferredStep B S V k

theorem linear_of_deferred (make : DeferredInstallation) : LinearSegmentDissection := by
  refine linear_of_generic (W:=budget) (C:=1057*8712*17) (fun k _ => budget_le k) ?_
  intro k hk ι B size
  have pos : 0 < k := by omega
  obtain ⟨_,hc,_,hK,room,scale,large⟩ := shadow_room pos
  apply segment_bound_of_scales (by omega : 1 ≤ k) hc hK room scale large ι B size
  intro S V input
  exact DeferredStep.scales (make k hk ι B size S V input) pos size input

theorem real_of_deferred (make : DeferredInstallation) : RealEpsilonDissection :=
  real_of_linear (linear_of_deferred make)


end MISR.Integration.Global

namespace MISR.Statement

theorem of_deferred (make : MISR.Integration.Global.DeferredInstallation) : Target :=
  target_iff.mpr (MISR.Integration.Global.real_of_deferred make)

end MISR.Statement

namespace MISR.Integration.Global

/-- Each original slot may retain one center. The clipped ends can each use
s pieces, with up to 2^(2m) physical lists per piece. This inequality does
not assert the existence of such lists. -/
theorem deferred_size {k : ℕ} (hk : 0 < k) {slots pieces out : ℕ}
    (count : pieces ≤ 2*s k*slots)
    (assembled : out ≤ slots + 2^(2*m k) * pieces) :
    out ≤ 2^(13*m k) * slots := by
  have h : 1024 ≤ m k := by unfold m; omega
  have sq : s k ≤ 2^(2*m k) := by
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  have coeff : 2^(2*m k) * (2*s k) ≤ 2^(4*m k+1) := by
    calc
      _ ≤ 2^(2*m k) * (2*2^(2*m k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
      _ = 2^(4*m k+1) := by rw [← Nat.pow_succ',← Nat.pow_add]; congr 1; omega
  have more : 1 + 2^(4*m k+1) ≤ 2^(13*m k) := by
    have pos : 0 < 2^(4*m k+1) := by positivity
    have big : 2^(4*m k+1+1) ≤ 2^(13*m k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at big
    omega
  refine assembled.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _).trans ?_)
  have cap := Nat.mul_le_mul_right slots
    ((Nat.add_le_add_left coeff 1).trans more)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc (2^(2*m k))] at cap
  exact cap

/-- The previous list constraint implies the relaxed one. The loss record,
vertices and physical stage are unchanged. -/
theorem defer_of_finite (make : FiniteInstallation) : DeferredInstallation := by
  intro k hk ι B size S V input g h t e adv load floor stop D A prepared many
  obtain ⟨I,F,⟨w⟩⟩ := make k hk ι B size S V input adv load floor stop D A prepared many
  exact ⟨I,F,⟨w.lists,w.pending,w.initial,w.atoms,w.steps,
    w.finalCount.trans (Nat.le_mul_of_pos_left _ (by positivity)),w.stats,w.active,
    w.skipped,w.charge,w.reserve,w.old,w.fresh⟩⟩

end MISR.Integration.Global
