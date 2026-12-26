module
public import RealPLFamily
public import GlobalActual
@[expose] public section

/-! Each newly assigned, nondiscarded identifier has a unique physical
edge. Its positive tip already identifies its pending interval and
physical parameter. Simultaneous cell ownership then fixes its label. -/
namespace MISR.Integration.Global.Landing
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Levels
open Lax610153.Extensions Lax610153.Required Lax610153.TimeRanges
open Lax610153.Deletions (eligible)
open MISR.Walk MISR.Walk.Overlay
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h} {g : Rules ι}

noncomputable def freshIds (_A : Landing D t e) : Finset ι :=
  (h.q.free \ t.q.free).filter (fun i => S i ∉ Rod.bar '' discarded t.A)

abbrev FreshId (A : Landing D t e) := {i // i ∈ A.freshIds}

theorem mem_freshIds (A : Landing D t e) {i : ι} :
    i ∈ A.freshIds ↔ i ∈ h.q.free \ t.q.free ∧ S i ∉ Rod.bar '' discarded t.A :=
  Finset.mem_filter

theorem freshId_count (A : Landing D t e) :
    Fintype.card A.FreshId ≤ (h.q.free \ t.q.free).card := by
  rw [Fintype.card_coe]
  exact Finset.card_filter_le _ _

structure Hit (A : Landing D t e) (i : A.FreshId) where
  rod : Rod
  bar : rod.bar = S i.val
  eligible : rod ∈ eligible h.A t.A
  key : A.Key
  param : {x // (A.P.pending key.1).cell key.2 x}
  edge : ActualEdge t.A t.book.R rod
    ((A.P.pending key.1).pair.tip false param.val,(A.P.pending key.1).pair.tip true param.val)

noncomputable def hit (A : Landing D t e) (adv : Advance g MateRound.neutralPolicy h e t)
    (i : A.FreshId) : A.Hit i := by
  apply Classical.choice
  obtain ⟨hi,ok⟩ := A.mem_freshIds.mp i.property
  obtain ⟨j,f,bar,elig,act,a,x,dom,l,r⟩ := A.born adv hi ok
  obtain ⟨q,cell⟩ := (A.P.pending a).exists_cell dom
  refine ⟨⟨j,bar,elig,(a,q),⟨x,cell⟩,?_⟩⟩
  change ActualEdge _ _ j ((A.P.pending a).pair.tip false x,(A.P.pending a).pair.tip true x)
  rw [l,r]
  exact act

namespace Hit
variable {A : Landing D t e} {i : A.FreshId} (p : A.Hit i)

theorem active : p.key.2 ∈ (A.P.pending p.key.1).atoms :=
  ((A.P.pending p.key.1).mem_atoms _).mpr ⟨_,p.param.property⟩

theorem rod_unique {j : Rod} (hj : j ∈ t.A.D) (bar : j.bar = S i.val) : p.rod = j := by
  by_contra ne
  have away := (t.recorded.diagram.generic p.rod p.eligible.1.1 j hj ne).1
  rw [p.bar,bar] at away
  have ne' : (heights (S i.val)).Nonempty := by unfold heights; split <;> simp
  obtain ⟨z,hz⟩ := ne'
  exact Set.disjoint_left.mp away hz hz

theorem identify {j : Rod} (hj : j ∈ t.A.D) (bar : j.bar = S i.val)
    {f : Tick × Tick} (act : ActualEdge t.A t.book.R j f)
    {a : A.Key} {x : ℝ} (cell : (A.P.pending a.1).cell a.2 x)
    (left : (A.P.pending a.1).pair.tip false x = f.1) :
    p.rod = j ∧ p.key = a ∧ p.param.val = x ∧
    (A.P.pending a.1).pair.tip true x = f.2 := by
  have eq := p.rod_unique hj bar
  subst j
  have same := p.edge.unique act
  have l := (congrArg Prod.fst same).trans left.symm
  obtain ⟨first,_,val⟩ := A.P.matching p.key.1 a.1 false false p.param.val x
    p.param.property.1 cell.1 l
  subst x
  have q : p.key.2 = a.2 := (A.P.pending p.key.1).cell_unique p.param.property
    (by rw [← first] at cell; exact cell)
  refine ⟨rfl,Prod.ext first q,rfl,?_⟩
  rw [← first]
  exact congrArg Prod.snd same

theorem unique (q : A.Hit i) : p = q := by
  obtain ⟨hr,hk,ht,_⟩ := p.identify q.eligible.1.1 q.bar q.edge
    (a:=q.key) q.param.property rfl
  cases p with
  | mk r _ _ a x _ =>
    cases q with
    | mk s _ _ b y _ =>
      change r = s at hr
      change a = b at hk
      subst s b
      have eq : x = y := Subtype.ext ht
      subst y
      rfl

end Hit
end MISR.Integration.Global.Landing
