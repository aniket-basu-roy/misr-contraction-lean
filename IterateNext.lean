module
public import IterateState
@[expose] public section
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

noncomputable abbrev round := Y.F.round completeReal a Y.full d π

abbrev Lose := {u : Y.X.Outside a // ¬ Y.X.accepted a d π u}

def forget (i : Y.Lose a d π) := i.val.val

theorem forget_injective : Function.Injective (Y.forget a d π) :=
  fun _ _ eq => Subtype.ext (Subtype.ext eq)

noncomputable abbrev tables := (Y.round a d π).table (Y.F.displays completeReal a)

variable {z : ℕ} (out : ℕ → Space z (Y.round a d π).next)
    (pk : (Y.round a d π).Packed (Y.tables a d π) out)
    (lim : Limit (m k) out)
    (post : Staggered (Set Cell) ℝ (m k) (oldOffers out))

noncomputable def carried (q : (Y.round a d π).Loss) :
    Pending ℝ (m k) (fun i => Norm.layer (out i)) :=
  let R := Y.round a d π
  let G := R.carry out (R.cover _ out pk) (R.final_safe _ out pk) q
  ⟨G.pair,G.free,
    fun x h w j hj => (Norm.covered _ _).mpr (G.covered x h w j hj),
    fun x h w j hj => (Norm.pathOnly _ _).mpr (G.path x h w j hj)⟩

theorem source (q : (Y.round a d π).Loss) (x : ℝ)
    (h : (Y.carried a d π out pk q).pair.dom x) :
    let H := Y.F.pending q.val.1.parent.1
    H.pair.dom x ∧ ∀ w,
      (Y.carried a d π out pk q).pair.tip w x = H.pair.tip w x := by
  let y : (Y.F.plan completeReal a).Point :=
    ⟨q.val.1,x,((d.piece_dom q.val x).mp h).1⟩
  exact ⟨y.origin.1.1,fun w => (y.origin.2 w).1⟩

noncomputable def afterFrame :
    PendingFrame r (Y.round a d π).Loss (fun i => Norm.layer (out i)) where
  ids := (Y.round a d π).losses.attach
  all := List.mem_attach _
  pending := Y.carried a d π out pk
  matching :=
    let R := Y.round a d π
    R.carry_matching out (R.cover _ out pk) (R.final_safe _ out pk)
  signs := Y.signs
  prior := next_common (Y.round a d π) out Y.prior Y.fresh a
  cover := fun v x =>
    let R := Y.round a d π
    (Norm.covered _ _).trans ((R.cover _ out pk v _).trans (Y.cover v x))
  sound := by
    intro v x y off
    let R := Y.round a d π
    let U := Y.F.displays completeReal a
    by_cases new : R.flag (x,y)
    · exact next_common R out Y.prior Y.fresh v x y (R.added ((R.flag_iff x y).mp new))
    · have zero : hits R.flag [(x,y)] = 0 := by simp [hits,new]
      exact Y.sound v x y (R.unchanged U out pk v.val v.isLt _ ((Norm.offer _ _).mp off) zero)
  first := fun _ _ plain => Norm.first _ plain
  full :=
    let R := Y.round a d π
    R.carry_full out (R.cover _ out pk) (R.final_safe _ out pk)
  fresh := by
    intro q x h
    have p := Y.source a d π out pk q x h
    dsimp only at p
    rw [p.2 false,p.2 true]
    exact Y.fresh _ _ p.1
  pl := by
    intro q w
    let G := (Y.carried a d π out pk q).pair
    refine ((Y.pl q.val.1.parent.1 w).restrict G.convex
      (fun t h => (Y.source a d π out pk q t h).1)).congr ?_
    intro t h
    exact congrArg (fun x : Tick => x.1.2) ((Y.source a d π out pk q t h).2 w).symm
  lim := fun v j cyc live => lim v j cyc ((Norm.live _ j).mp live)
  hist := by rw [Norm.allOffers]; exact post

theorem locate (i : Y.Lose a d π) :
    ∃ l : (Y.afterFrame a d π out pk lim post).Loc, ∀ w,
      ((Y.afterFrame a d π out pk lim post).pending l.key.1).pair.tip w l.x.val =
        Y.X.physical (Y.forget a d π i) w := by
  obtain ⟨q,dom,eq⟩ := Y.X.lost_pending a d π Y.full i.val i.property
  let G := Y.afterFrame a d π out pk lim post
  obtain ⟨s,h⟩ := (G.pending q).exists_cell (x:=(Y.X.x i.val.val).val) dom
  exact ⟨⟨(q,s),⟨_,h⟩⟩,eq⟩

variable [Fintype ι]

noncomputable def afterState :
    State r (Y.Lose a d π) :=
  (Y.afterFrame a d π out pk lim post).start
    (fun i => (Y.locate a d π out pk lim post i).choose)

theorem afterPair (i : Y.Lose a d π) :
    (Y.afterState a d π out pk lim post).pair i = Y.pair (Y.forget a d π i) :=
  let e := (Y.locate a d π out pk lim post i).choose_spec
  Prod.ext (e false) (e true)

theorem afterCount :
    let Z := Y.afterState a d π out pk lim post
    Nonempty (Counts (m k) Y.lists Y.F.ids.length Z.lists Z.F.ids.length) := by
  intro Z
  let R := Y.round a d π
  have meas := Y.F.installed_counts completeReal a Y.full d π (Y.tables a d π)
    (R.installed _ out pk)
  change Nonempty (Counts _ _ _ (Round.total (m k) (fun i => Norm.layer (out i)))
    R.losses.attach.length)
  rw [Norm.total,List.length_attach]
  exact ⟨meas⟩

theorem afterCycle (v : Fin (m k)) (j : Fin z) (cyc : ((out v.val).rows j).cyclic = true) :
    let Z := Y.afterState a d π out pk lim post
    (Z.L v.val).rows j = (out v.val).rows j ∧
      (Z.L v.val).cyclicWords j = (out v.val).cyclicWords j :=
  ⟨Norm.same _ cyc,rfl⟩

theorem afterPrimitive (v : Fin (m k)) (x y : Tick) :
    let Z := Y.afterState a d π out pk lim post
    (Z.L v.val).Primitive x y ↔ (out v.val).Primitive x y :=
  Norm.primitive _ _ _

end State
end MISR.Integration.Iteration
