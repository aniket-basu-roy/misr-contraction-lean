module
public import IterateTrace
public import EndOpenReserve
@[expose] public section

/-! The one-round implication for marked pairs. A pending pair is free at
the beginning of its election. Thus a new primitive realization must be a
bridge, even when the old primitive lists also carry cyclic permissions. -/
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Bands (states)
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic
open Destination (Space)
open Destination.Native.Reseal Destination.Native.Render Election
open scoped Classical
variable {B : Cell} {A : Source B} {k : ℕ} {r : Record A (m k) (s k)} {ι : Type}

namespace State
variable (Y : State r ι) (a : Fin (m k))
    (d : DecisionData (Y.F.plan completeReal a)) (π : List (Y.F.plan completeReal a).Atom)
    {z : ℕ} (out : ℕ → Space z (Y.round a d π).next)
    (pk : (Y.round a d π).Packed (Y.tables a d π) out)
    (b : Pages (Y.round a d π) (Y.F.displays completeReal a) out)
    (u : Destination.Native.Render.Slots (Y.round a d π) (Y.F.displays completeReal a) out → Fin (s k))
    (Q : Destination.Native.Render.Slots (Y.round a d π) (Y.F.displays completeReal a) out → Finset (Set ℝ))
    (T : Destination.Native.Render.Slots (Y.round a d π) (Y.F.displays completeReal a) out → Set ℝ → Fin (s k) → Set ℝ)
    [Fintype ι]

omit [Fintype ι] in
include pk in
theorem bridge (v : Fin (m k)) (i : ι)
    (onPath : (out v.val).Primitive (Y.pair i).1 (Y.pair i).2) :
    (Y.round a d π).BridgeEdge v (Y.pair i).1 (Y.pair i).2 := by
  let R := Y.round a d π
  have either := (R.primitive_edges v (Y.tables a d π) _ _).mp
    ((R.packed_edges (Y.tables a d π) out pk v _ _).mp onPath)
  apply either.resolve_left
  intro old
  have no : Y.mate (Y.pair i).1 = none :=
    (Y.F.pending _).free _ (Y.X.x i).property.1 false
  exact (Option.some_ne_none _) (old.used.symm.trans no)

include pk in
theorem gained (fits : Y.Fits a d π out b u Q T)
    (i : ι) (done : ¬ ∃ j, Y.forget a d π j = i) (v : Fin (m k))
    (pay : ¬ Y.X.skipped a (Y.X.ordinaryDrop a d π Y.full)
      ((fromPages b (Y.X.resolve a) Y.pair).lost u) v i)
    (away : birthReserve (Y.round a d π) (Y.F.displays completeReal a) (Y.pair i) ≠ some v) :
    Y.Gains a d π out b u Q T v (Y.pair i) := by
  have uncut : ¬ Y.X.Cut a i := fun bad => pay (.inl bad)
  have ok : ¬ Y.X.ordinaryDrop a d π Y.full v i := fun bad => pay (.inr (.inl bad))
  by_cases inner : Y.X.Interior a i
  · have yes : Y.X.resolve a i := ⟨uncut,inner⟩
    by_cases cyclic : (Y.F.pending (Y.X.key i).1).InternalAt (Y.X.key i).2 v
    · have preserve : (Y.round a d π).omitIndex (Y.X.key i) ≠ v :=
        fun h => ok (.inl ⟨yes,h⟩)
      obtain ⟨j,same,hit⟩ := internal_page Y.X i yes pk b v cyclic preserve
      subst v
      refine .inr ⟨j,rfl,hit,?_⟩
      rcases reserve_hit Y.X i yes j (b j) (u j) hit away with auth | fixed
      · exact .inr ⟨auth,(fits j).2.2.2 i ⟨yes,hit,auth⟩ (fun h => pay (.inr (.inr h)))⟩
      · exact .inl fixed
    · exact .inl (Y.bridge a d π out pk v i
        (((Y.round a d π).after_interior _ out pk v inner).mpr cyclic))
  · let t : Y.X.Outside a := ⟨i,uncut,inner⟩
    have win : Y.X.accepted a d π t := Classical.byContradiction
      fun bad => done ⟨⟨t,bad⟩,rfl⟩
    exact .inl (Y.bridge a d π out pk v i (Y.X.ordinary_installed a d π Y.full out pk t win v ok))

theorem hop (rule : UpdateRule k) (pos : 0 < k) (f : Y.Stock) :
    Nonempty (Hop Y f) := by
  have mpos : 0 < m k := by unfold m; omega
  have sq : 0 < s k := pow_pos mpos _
  obtain ⟨a,cheap⟩ := Y.X.first mpos
  obtain ⟨d,_,run⟩ := install_resealed Y.F a Y.full Y.lim Y.hist
  obtain ⟨π,_,prio⟩ := Y.X.ordering a d
  obtain ⟨z,out,packed,lim,post,_⟩ := run π
  let R := Y.round a d π
  let U := Y.F.displays completeReal a
  have pk : R.Packed (Y.tables a d π) out := packed.1
  let b : Pages R U out := fun j =>
    Classical.choice (new_page sq j.property Y.prior Y.fresh)
  obtain ⟨u,Q,T,price,_,fits⟩ := uniform b (Y.X.resolve a) Y.pair mpos
  obtain ⟨g,keep⟩ := rule Y a d π out pk b u Q T fits f
  let H := fromPages b (Y.X.resolve a) Y.pair
  let skip := Y.X.skipped a (Y.X.ordinaryDrop a d π Y.full) (H.lost u)
  obtain ⟨stats,start,last,_,_,_,charge⟩ :=
    Y.X.account a d π cheap prio _ (H.lost u) (Y.X.drop_count a d π Y.full) price
  obtain ⟨step⟩ := Y.afterCount a d π out pk lim post
  refine ⟨⟨Y.Lose a d π,inferInstance,Y.afterState a d π out pk lim post,g,
    Y.forget a d π,Y.afterPair a d π out pk lim post,step,stats,start,?_,skip,charge.ge,
    fun i => birthReserve R U (Y.pair i),fun v e p => keep v e (.inl p),?_⟩⟩
  · exact last.trans (tally_sub (fun i => ¬ Y.X.accepted a d π i)).symm
  · exact fun i done v pay away => keep v _ (.inr
      (Y.gained a d π out pk b u Q T fits i done v pay away))

end State

theorem State.run (rule : UpdateRule k) (pos : 0 < k) (t : ℕ) [Fintype ι]
    (Y : State r ι) (f : Y.Stock) : Nonempty (RecordRun Y f t) := by
  induction t generalizing ι with
  | zero => exact ⟨RecordRun.nil Y f⟩
  | succ t ih =>
    obtain ⟨h⟩ := Y.hop rule pos f
    let _ := h.finite
    obtain ⟨b⟩ := ih h.Z h.g
    exact ⟨RecordRun.cons h b⟩

end MISR.Integration.Iteration
