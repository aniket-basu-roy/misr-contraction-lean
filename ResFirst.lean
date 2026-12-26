module
public import ResElect
public import RenderLanding
public import RealPLMarks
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

noncomputable def Prepared.sample :
    Sample (p.family (A.marks adv)) A.FreshId where
  key i := (A.hit adv i).key
  x i := (A.hit adv i).param
  listed i := p.hit_actual adv i

/-- Input identifiers, atom labels, marks, charts, common cut, decision data,
priority order, installed layer and the updated history are all constructed. -/
theorem Prepared.contract (hk : 0 < k) :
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
          ∀ {v : Fin (m k)} {C : Cycle (s k)} (c : Chart (m k) v.val C),
            FullSlot c (A.Y v.val) → FullSlot c (out v.val) := by
  intro F X
  obtain ⟨r,small⟩ := X.first (by unfold m; omega)
  obtain ⟨d,valid,run⟩ := install_resealed F r A.P.full A.live_cap A.hist
  obtain ⟨π,perm,wins⟩ := X.ordering r d
  obtain ⟨z,out,packed,lim,post,measure,cost,keep,_⟩ := run π
  exact ⟨r,small,d,valid,π,perm,wins,z,out,packed,lim,post,measure,cost,fun c h => keep c h⟩

end MISR.Integration.Global.Landing
