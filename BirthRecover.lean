module
public import BirthBudget
@[expose] public section
namespace MISR.Integration.Destination.Native.Birth
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Required
open Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement Lax610153.Update
open Lax610153.Spines Lax610153.Combs
open Lax610153.StripFamily (protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

open Lax610153.Versions (Record)
open Lax610153Proofs
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round

variable {m : ℕ} {B : Cell} {j : Rod} {A T D : Source B} {R V W : Ranges}
    {initial final after : Tick → Option Tick} {τ υ : Stamps m}
    {e f g : Tick × Tick} {w : Versions m × ℕ}

/-- Start with no stamps, even for initially assigned pairs. A read is
either empty in both directions, or it identifies a real installation,
with both directed edges still present in the common matching. -/
theorem Trace.recover (history : Trace j m A R initial (fun _ => none) T V final τ)
    (a : ActualEdge A R j e) :
    ∃ f, ActualEdge T V j f ∧ τ f.swap = τ f ∧
      ∀ w, τ f = some w → final f.1 = some f.2 ∧ final f.2 = some f.1 ∧
        ∃ b : Start m, b.j = j ∧ b.stamp = w := by
  induction history with
  | start => exact ⟨e,a,rfl,by intro w h; contradiction⟩
  | @rebuild T V mate τ J n N L plan _ Q U out built ih =>
    obtain ⟨f,af,sym,read⟩ := ih
    refine ⟨f,af,?_,?_⟩
    · rw [update,update,Q.physicalStamp_swap,sym]
    intro w hw
    by_cases h : ∃ l, ReturnAt plan l f
    · obtain ⟨l,h⟩ := h
      rw [update,Q.physicalStamp_return U h] at hw
      exact ⟨new_pair Q h,new_pair Q (birth_reverse h),
        ⟨B,T,V,j,f,af,J,n,mate,L,plan,Q,U,l,h⟩,rfl,Option.some.inj hw⟩
    · rw [update,Round.physicalStamp,dif_neg h] at hw
      obtain ⟨xy,yx,b⟩ := read w hw
      exact ⟨Q.old xy,Q.old yx,b⟩
  | @panel T T' mate τ N G H J K ι S t d s r u _ geo keep marks ok bd common ih =>
    obtain ⟨f,af,sym,read⟩ := ih
    obtain ⟨b,ab,sent⟩ := af.transfer geo keep marks ok bd
    have rev : Sent (fromChange bd).send f.swap b.swap := ⟨sent.2,sent.1⟩
    have pair := moved_matching bd.transfer r.pairs
    refine ⟨b,ab,by rw [pull_sent rev,pull_sent sent,sym],?_⟩
    intro w hw
    rw [pull_sent sent] at hw
    obtain ⟨x,y,start⟩ := read w hw
    exact ⟨(lookup_iff pair.matching _ _).mpr
      ((sent_moved_iff bd sent).mpr (common _ _ x)),(lookup_iff pair.matching _ _).mpr
      ((sent_moved_iff bd rev).mpr (common _ _ y)),start⟩

/-- A sighting anywhere in a history can be read at the last surviving
panel. This statement starts from the physical rod alone. -/
theorem Trace.stable (pre : Trace j m A R initial (fun _ => none) T V final τ)
    (post : Trace j m T V final τ D W after υ)
    (a : ActualEdge A R j e) (b : ActualEdge T V j f) (c : ActualEdge D W j g)
    (seen : τ f = some w ∨ τ f.swap = some w) :
    υ g = some w ∧ υ g.swap = some w ∧ ∃ z : Start m, z.j = j ∧ z.stamp = w := by
  obtain ⟨x,bx,eq,p⟩ := pre.recover a
  have u := bx.unique b
  subst x
  rw [eq,or_self] at seen
  obtain ⟨ab,ba,birth⟩ := p _ seen
  obtain ⟨y,cy,_,_,l,r⟩ := post.read b ab ba
  have v := cy.unique c
  subst y
  exact ⟨l.trans seen,r.trans (eq.trans seen),birth⟩

/-- The last surviving snapshot suffices, even if the rod is later
discarded. Different segments may stop at different panels. -/
structure Snapshot (M : ℕ) where
  B : Cell
  j : Rod
  D : Source B
  W : Ranges
  after : Tick → Option Tick
  υ : Stamps M
  g : Tick × Tick
  actual : ActualEdge D W j g

def Snapshot.saw (d : Snapshot m) (w : Versions m × ℕ) :=
  ∃ (A T : Source d.B) (R V : Ranges) (initial final : Tick → Option Tick) (τ : Stamps m)
    (e f : Tick × Tick), ActualEdge A R d.j e ∧ ActualEdge T V d.j f ∧
      Trace d.j m A R initial (fun _ => none) T V final τ ∧
      Trace d.j m T V final τ d.D d.W d.after d.υ ∧ (τ f = some w ∨ τ f.swap = some w)

theorem Snapshot.read {d : Snapshot m} (h : d.saw w) :
    d.υ d.g = some w ∧ ∃ z : Start m, z.j = d.j ∧ z.stamp = w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,pre,post,seen⟩ := h
  obtain ⟨u,_,v⟩ := pre.stable post a b d.actual seen
  exact ⟨u,v⟩

theorem Snapshot.unique {d : Snapshot m} {w' : Versions m × ℕ}
    (a : d.saw w) (b : d.saw w') : w = w' :=
  Option.some.inj ((Snapshot.read a).1.symm.trans (Snapshot.read b).1)

end MISR.Integration.Destination.Native.Birth
