module
public import CarveLanding
public import CarveOmit
public import CarveAll
public import GlobalMarked
@[expose] public section
namespace MISR.Integration.Global.Landing
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Levels
open Lax610153.Extensions Lax610153.Required Lax610153.TimeRanges Lax610153.CyclicStrip
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Destination.Native.Reseal Election Lax610153Proofs
open Destination.Native.Render RealPL
open scoped Classical
variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h} {g : Rules ι}
    {A : Landing D t e} (p : A.Prepared) (adv : Advance g MateRound.neutralPolicy h e t)

/-- Compute the first numerical ledger from the actual ordinary omissions,
residue election and simultaneous carving of the installed layer. -/
theorem Prepared.first_ledger (hk : 0 < k) :
    let F := p.family (A.marks adv)
    let X := p.sample adv
    ∃ r : Fin (m k), m k * tally (X.Cut r) ≤ Fintype.card A.FreshId ∧
      ∃ d : DecisionData (F.plan completeReal r), d.Valid ∧
      ∃ π ∈ orders d.atoms,
        tally (fun i => ¬ X.accepted r d π i) ≤ 2 * tally (X.accepted r d π) ∧
        let R := F.round completeReal r A.P.full d π
        let U := F.displays completeReal r
        ∃ z, ∃ out : ℕ → Destination.Space z R.next,
          R.Installed (R.table U) out ∧ Limit (m k) out ∧
          Staggered (Set Cell) ℝ (m k) (oldOffers out) ∧
          Nonempty (Counts (m k) (Round.total (m k) A.Y) A.P.ids.length
            (Round.total (m k) out) R.losses.length) ∧
          primitiveRows (m k) out ≤ 2^(m k) * Round.total (m k) out ∧
          (∀ {v : Fin (m k)} {C : Cycle (s k)} (c : Chart (m k) v.val C),
            FullSlot c (A.Y v.val) → FullSlot c (out v.val)) ∧
          ∃ b : Pages R U out,
          let H := fromPages b (X.resolve r) (fun i => (A.hit adv i).pair)
          ∃ u : Destination.Native.Render.Slots R U out → Fin (s k), ∃ Q : Destination.Native.Render.Slots R U out → Finset (Set ℝ),
          ∃ T : Destination.Native.Render.Slots R U out → Set ℝ → Fin (s k) → Set ℝ,
          m k * (∑ v, tally (H.lost u v)) ≤ tally (X.resolve r) ∧
          (∑ j, ∑ W ∈ Q j, {I | (∃ w, T j W w = I) ∧ I.Nonempty}.ncard) ≤
            2*s k*Fintype.card (Destination.Native.Render.Slots R U out) ∧
          (∀ j, CoreFringe (H.C j).h (H.C j).num (s k) (u j) (Lax610153.Bands.time '' (H.C j).base) (Q j) ∧
            (∀ live : (Destination.Native.Render.middle (u j) (H.C j)).Nonempty, Regular (center (u j) (H.C j)) ∧
              (startCenter (u j) (H.a j) (H.mounts j) (H.rows j) live).Available (H.L j)) ∧
            (∀ W ∈ Q j, Border (H.a j) W (T j W)) ∧
            ∀ i, Eligible b (X.resolve r) (fun t => (A.hit adv t).pair) j i →
              ¬ H.lost u j.val.1 i →
              Edges (H.C j) (u j) (Q j) (T j) (A.hit adv i).pair.1 (A.hit adv i).pair.2) ∧
          let dropAt := X.ordinaryDrop r d π A.P.full
            ∃ b : RoundStats (m k) 1, b.pending 0 = Fintype.card A.FreshId ∧
              b.pending 1 = tally (fun i => ¬ X.accepted r d π i) ∧
              b.interior 0 = tally (X.resolve r) ∧ b.selected 0 = tally (X.accepted r d π) ∧
              b.cut 0 = tally (X.Cut r) ∧
              b.charged 0 = ∑ v, tally (X.skipped r dropAt (H.lost u) v) := by
  intro F X
  obtain ⟨r,cheap,d,valid,π,per,prio,z,out,installed,lim,hist,n,cost,kept,
      b,u,Q,T,charge,count,ok,budget⟩ := p.carved adv hk
  exact ⟨r,cheap,d,valid,π,per,prio,z,out,installed,lim,hist,n,cost,
    fun c h => kept c h,b,u,Q,T,charge,count,ok,
    budget _ (X.drop_count r d π A.P.full)⟩

end MISR.Integration.Global.Landing
