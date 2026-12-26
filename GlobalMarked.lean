module
public import GlobalReduced
public import RealPLMarks
@[expose] public section

/-! Convert the global assignment test to the finite marked identifiers.
Both supported tips of an actual edge rule out a discarded tooth.
In particular the status below is independent of all witness choices. -/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153.Sweeps
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}
    {D : FrameData h} {A : Landing D t e} {T : Fin (m k) → Finset ι}

/-- Any actual represented tooth is supported, independently of the
pending map or the choice of a version. -/
theorem supported_bar {P : Source B} {R : Ranges} {j : Rod} {f : Tick × Tick}
    (actual : ActualEdge P R j f) : j.bar ∉ Rod.bar '' discarded P := by
  obtain ⟨l,_,_,C,hc,Q,hq,u,hu,v,hv,eu,ev,_⟩ := actual
  have hj : j ∈ P.D := by
    have a := in_plan P.plan hu.1
    rw [eu] at a
    exact a
  rintro ⟨r,⟨w,⟨hw,_,bad⟩,e⟩,bar⟩
  change w.tip.rod = r at e
  have he : r = j := by
    by_contra ne
    have hr := in_plan P.plan hw
    rw [e] at hr
    have dis := (P.plan.diagram.generic r hr j hj ne).1
    rw [bar] at dis
    have ne' : (heights j.bar).Nonempty := by unfold heights; split <;> simp
    obtain ⟨x,hx⟩ := ne'
    exact Set.disjoint_left.mp dis hx hx
  rcases hdir : w.tip.high with _|_
  · have same : v = w := (drawn_info P.plan.done.1).2.2 hv.1 hw
      (ev.trans (congrArg₂ Tip.mk (e.trans he).symm hdir.symm))
    subst v
    obtain ⟨x,hx,s⟩ := hv.2.2
    exact bad ⟨x,hx,Q,hq,s⟩
  · have same : u = w := (drawn_info P.plan.done.1).2.2 hu.1 hw
      (eu.trans (congrArg₂ Tip.mk (e.trans he).symm hdir.symm))
    subst u
    obtain ⟨x,hx,s⟩ := hu.2.2
    exact bad ⟨x,hx,C,hc,s⟩

namespace Landing
variable (A : Landing D t e) (adv : Advance g MateRound.neutralPolicy h e t)

noncomputable def Hit.pair {A : Landing D t e} {i : A.FreshId} (p : A.Hit i) : Tick × Tick :=
  ((A.P.pending p.key.1).pair.tip false p.param.val,
    (A.P.pending p.key.1).pair.tip true p.param.val)

theorem real_hit {i : ι} (new : i ∈ h.q.free \ t.q.free)
    {j : Rod} (bar : j.bar = S i) {f : Tick × Tick} (actual : ActualEdge t.A t.book.R j f) :
    ∃ z : A.FreshId, z.val = i ∧ (A.hit adv z).pair = f := by
  have ok : S i ∉ Rod.bar '' discarded t.A := bar ▸ supported_bar actual
  let z : A.FreshId := ⟨i,A.mem_freshIds.mpr ⟨new,ok⟩⟩
  have hj : j ∈ t.A.D := by
    obtain ⟨_,_,_,_,_,_,_,_,hu,_,_,eq,_⟩ := actual
    have a := in_plan t.A.plan hu.1
    rw [eq] at a
    exact a
  have same := (A.hit adv z).rod_unique hj bar
  refine ⟨z,rfl,(A.hit adv z).edge.unique ?_⟩
  rw [same]
  exact actual

include adv in
theorem fresh_test {i : ι} :
    i ∈ A.freshIds ↔ i ∈ h.q.free \ t.q.free ∧
      ∃ j, j.bar = S i ∧ ∃ f, ActualEdge t.A t.book.R j f := by
  constructor
  · intro hi
    let p := A.hit adv ⟨i,hi⟩
    exact ⟨(A.mem_freshIds.mp hi).1,p.rod,p.bar,p.pair,p.edge⟩
  · rintro ⟨new,j,bar,f,act⟩
    exact A.mem_freshIds.mpr ⟨new,bar ▸ supported_bar act⟩

theorem births_eq : births h t V = A.freshIds ∩ V := by
  ext i
  simp only [births,Finset.mem_filter,Finset.mem_inter,A.mem_freshIds]
  exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)

include adv in
theorem physical_demand : Demand A ↔ Nonempty A.FreshId := by
  constructor
  · rintro ⟨i,new,j,bar,f,act,_⟩
    exact ⟨i,A.mem_freshIds.mpr ⟨new,bar ▸ supported_bar act⟩⟩
  · rintro ⟨i⟩
    let p := A.hit adv i
    exact ⟨i.val,(A.mem_freshIds.mp i.property).1,p.rod,p.bar,p.pair,p.edge,
      p.key.1,p.param.val,p.param.property.1,rfl,rfl⟩

end Landing
end MISR.Integration.Global
