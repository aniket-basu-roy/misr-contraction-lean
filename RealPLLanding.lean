module
public import RealPLFresh
public import RealPLTransfer
@[expose] public section

/-! Choose a destination with canonical coordinates. This removes the
arbitrary parameters hidden by the extensional graph and coverage
interfaces. No choice of the pending graph, cut set or permission table
is changed by this step. -/
namespace MISR.Integration.Global.Landing
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153.CyclicStrip
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer Lax610153.Update
open Lax610153.Intervals (added ValidArc)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι} {D : FrameData h}

structure Prepared (A : Landing D t e) : Prop where
  first : ∀ (v : Fin (m k)) j x, ((A.Y v.val).rows j).dom x →
    ((A.Y v.val).rows j).level 0 x = x
  native : ∀ a, ∃ ok : ValidArc t.A a.val, (A.P.pending a).pair = arcMap t.book ok

theorem prepare (A : Landing D t e) :
    ∃ E : Landing D t e, E.Prepared ∧ E.P.ids.length = A.P.ids.length ∧
      oldOffers E.Y = oldOffers A.Y ∧
      ∀ v, Plan.Round.size (E.Y v) = Plan.Round.size (A.Y v) ∧ rowsAt (E.Y v) = rowsAt (A.Y v) := by
  obtain ⟨Q,eq,ok⟩ := RealPL.canonical A.step t.book A.P
  let E : Landing D t e :=
    ⟨A.N,A.G,A.H,A.J,A.K,A.step,A.pr,fun v => RealPL.layer (A.Y v),
     fun v => RealPL.realized (A.out v),
     by rw [RealPL.allOffers]; exact A.lift,
     by rw [RealPL.allOffers]; exact A.hist,
     Q,by rw [eq]; exact A.count⟩
  exact ⟨E,⟨fun v j => RealPL.first_eq ((A.Y v.val).rows j),ok⟩,
    congrArg List.length eq,RealPL.allOffers A.Y,
    fun v => ⟨RealPL.size (A.Y v),RealPL.rows (A.Y v)⟩⟩

theorem arrive_prepared (hk : 0 < k) (adv : Advance g MateRound.neutralPolicy h e t)
    (loaded : t.A.M.Nonempty) (D : FrameData h) : ∃ E : Landing D t e, E.Prepared := by
  obtain ⟨A⟩ := arrive hk adv loaded D
  obtain ⟨E,done,_⟩ := A.prepare
  exact ⟨E,done⟩

theorem prior_sub (A : Landing D t e) (x y : Tick)
    (edge : priorMate h.book (change A.G A.J h.book.R t.book.R) x = some y) : t.book.P x y := by
  rw [A.pr.common]
  have pair := moved_matching A.pr.bounded.transfer h.book.pairs
  exact Or.inl ((lookup_iff pair.matching x y).mp edge)

theorem fresh_sub (A : Landing D t e) (a : added A.G A.H A.K) (x : ℝ)
    (dom : (A.P.pending a).pair.dom x) :
    t.book.P ((A.P.pending a).pair.tip false x) ((A.P.pending a).pair.tip true x) := by
  rw [A.pr.common]
  exact Or.inr (Or.inl ((A.P.graph _ _).mpr ⟨a,x,dom,rfl,rfl⟩))

theorem signs (A : Landing D t e) :
    ∃ σ : PortSigns (Set Cell), RealPL.Coherent t.book σ := by
  obtain ⟨f,reverse,agree⟩ := indexed_signs A.step.next t.book.range
  exact ⟨⟨f,reverse⟩,agree⟩

namespace Prepared
variable {A : Landing D t e} (p : A.Prepared)
include p

theorem legs (a : added A.G A.H A.K) (r : Bool) :
    Marked.PLOn (A.P.pending a).pair.dom ((A.P.pending a).pair.level r) := by
  obtain ⟨ok,eq⟩ := p.native a
  rw [eq]
  exact RealPL.arc_pl t.book ok r

theorem rows (v : Fin (m k)) (j : Fin (capacity k D.size t.A.M.ncard))
    (i : ℕ) (hi : i ≤ ((A.Y v.val).rows j).d) :
    Marked.PLOn ((A.Y v.val).rows j).dom (((A.Y v.val).rows j).level i) := by
  apply RealPL.row_pl A.prior_sub (A.Y v.val) j _ hi
  exact (Marked.PLOn.translate ((A.Y v.val).rows j).convex 0).congr
    (fun x hx => (add_zero x).trans (p.first v j x hx).symm)

theorem bounded (v : Fin (m k)) (j : Fin (capacity k D.size t.A.M.ncard)) :
    Marked.Bounded ((A.Y v.val).rows j).dom := by
  let U := (A.Y v.val).rows j
  refine ⟨t.book.R.lo (U.panel 0),t.book.R.hi (U.panel 0),?_⟩
  intro x hx
  have here := ((A.out v).cover (U.entry x 0)).mp ⟨j,0,x,Nat.zero_le _,hx,rfl⟩
  have b : U.level 0 x ∈ Set.Icc (t.book.R.lo (U.panel 0)) (t.book.R.hi (U.panel 0)) := here.2
  rw [show U.level 0 x = x from p.first v j x hx] at b
  exact b

/-- The native chart hypotheses hold on every returning atom of the
simultaneous overlay. This includes both orientations and singleton rows. -/
theorem charts (a : added A.G A.H A.K)
    (q : Signature (m k) (capacity k D.size t.A.M.ncard)) (v : Fin (m k))
    (ret : (A.P.pending a).InternalAt q v) :
    Nonempty (Marked.Charts (A.P.pending a) q v) := by
  obtain ⟨σ,co⟩ := A.signs
  exact ⟨ret,A.P.full a,p.bounded v _,σ,
    RealPL.signed_rows co A.prior_sub (A.Y v.val) _,
    RealPL.signed_pair co (A.fresh_sub a),p.legs a,
    fun r => p.rows v _ _ (((A.Y v.val).rows (q v r).1).last_le _)⟩

end Prepared
end MISR.Integration.Global.Landing
