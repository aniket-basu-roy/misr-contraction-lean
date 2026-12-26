module
public import ExtraElectRound
@[expose] public section
namespace MISR.Integration.Global.Landing
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Levels
open Lax610153.Extensions Lax610153.Required Lax610153.TimeRanges Lax610153.CyclicStrip
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Destination.Native.Reseal Election Lax610153Proofs
open scoped Classical
variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h} {g : Rules ι}
    {A : Landing D t e} (p : A.Prepared) (adv : Advance g MateRound.neutralPolicy h e t)

/-- The actual installed layer and its first round of the global
accounting. The trim hypothesis is exactly the bound obtained by
Trims.simultaneous, with P the uncut interior identifiers. -/
theorem Prepared.costed (hk : 0 < k) :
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
          ∀ dropAt trim : Fin (m k) → A.FreshId → Prop,
            (∑ v, tally (dropAt v)) ≤ 2*(tally (X.resolve r) + tally (X.accepted r d π)) →
            m k * (∑ v, tally (trim v)) ≤ tally (X.resolve r) →
            ∃ b : RoundStats (m k) 1, b.pending 0 = Fintype.card A.FreshId ∧
              b.pending 1 = tally (fun i => ¬ X.accepted r d π i) ∧
              b.interior 0 = tally (X.resolve r) ∧ b.selected 0 = tally (X.accepted r d π) ∧
              b.cut 0 = tally (X.Cut r) ∧
              b.charged 0 = ∑ v, tally (X.skipped r dropAt trim v) := by
  intro F X
  obtain ⟨r,cheap,d,valid,π,per,prio,z,out,installed,lim,hist,n,cost,kept⟩ := p.contract adv hk
  exact ⟨r,cheap,d,valid,π,per,prio,z,out,installed,lim,hist,n,cost,
    fun c h => kept c h,X.account r d π cheap prio⟩

end MISR.Integration.Global.Landing
