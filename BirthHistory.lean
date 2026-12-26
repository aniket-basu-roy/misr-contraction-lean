module
public import BirthActual
public import BirthInstalled
@[expose] public section

/-! Transport of a physical birth record through an arbitrary finite sequence
of geometric panel changes. Transfers are stored newest first. Neither the
partial inverse nor the carried record uses a version, a chart, or a choice
of phase origin at the destination. -/

namespace MISR.Integration.Destination.Native.Birth
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Required
open Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement Lax610153.Update
open Lax610153.Spines Lax610153.Combs
open Lax610153.StripFamily (protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

abbrev Change := Transfer (Set Cell) ℝ
abbrev Stamps (m : ℕ) := (Tick × Tick) → Option (Versions m × ℕ)

variable {m s : ℕ} {F : Change} {fs : List Change}
    {e f : Tick × Tick} {σ : Stamps m}

/-- An absent preimage has no record. -/
noncomputable def prior (F : Change) (y : Tick) : Option Tick := by
  classical
  exact if h : ∃ x, F.send x = some y then some h.choose else none

theorem prior_eq {x y : Tick} (h : F.send x = some y) : prior F y = some x := by
  have ex : ∃ x, F.send x = some y := ⟨x,h⟩
  rw [prior,dif_pos ex,F.inj _ _ _ ex.choose_spec h]

theorem prior_iff {x y : Tick} : prior F y = some x ↔ F.send x = some y := by
  refine ⟨?_,prior_eq⟩
  intro h
  unfold prior at h
  split at h
  · rename_i ex
    rw [← Option.some.inj h]
    exact ex.choose_spec
  · contradiction

noncomputable def pull (F : Change) (σ : Stamps m) (f : Tick × Tick) :=
  (prior F f.1).bind fun x => (prior F f.2).bind fun y => σ (x,y)

theorem pull_sent (c : Sent F.send e f) : pull F σ f = σ e := by
  rw [pull,prior_eq c.1,prior_eq c.2]
  rfl

noncomputable def through (σ : Stamps m) : List Change → Stamps m
  | [] => σ
  | F :: fs => pull F (through σ fs)

/-- Directed copies at the two ends of the history. -/
inductive CarriesEdge : List Change → (Tick × Tick) → (Tick × Tick) → Prop
  | start {e : Tick × Tick} : CarriesEdge [] e e
  | step {F : Change} {fs : List Change} {e f g : Tick × Tick} (old : CarriesEdge fs e f)
      (sent : Sent F.send f g) : CarriesEdge (F :: fs) e g

theorem CarriesEdge.swap (h : CarriesEdge fs e f) : CarriesEdge fs e.swap f.swap := by
  induction h with
  | start => exact .start
  | step _ sent ih => exact .step ih ⟨sent.2,sent.1⟩

theorem CarriesEdge.read (h : CarriesEdge fs e f) (σ : Stamps m) :
    through σ fs f = σ e := by
  induction h with
  | start => rfl
  | step _ c ih => rw [through,pull_sent c,ih]

/-- A lookup cannot manufacture a record from an unrelated pair. -/
theorem through_iff {v : Versions m × ℕ} :
    through σ fs f = some v ↔ ∃ e, CarriesEdge fs e f ∧ σ e = some v := by
  refine ⟨?_,?_⟩
  · induction fs generalizing f with
    | nil => exact fun h => ⟨_,.start,h⟩
    | cons F fs ih =>
      intro h
      rw [through,pull] at h
      obtain ⟨x,hx,hy⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y,hy,read⟩ := Option.bind_eq_some_iff.mp hy
      obtain ⟨e,c,hσ⟩ := ih (f := (x,y)) read
      exact ⟨e,.step c ⟨prior_iff.mp hx,prior_iff.mp hy⟩,hσ⟩
  · rintro ⟨e,c,h⟩
    exact (c.read σ).trans h

/-- This is the direct image of a *single* predicate through the history.
No intermediate reinstallation or deletion is being asserted here. -/
def image (P : Lax610153.Walks.System) : List Change → Lax610153.Walks.System
  | [] => P
  | F :: fs => moved (fun x y => F.send x = some y) (image P fs)

theorem CarriesEdge.image_iff (h : CarriesEdge fs e f) (P : Lax610153.Walks.System) :
    image P fs f.1 f.2 ↔ P e.1 e.2 := by
  induction h with
  | start => exact Iff.rfl
  | @step F fs e f g old c ih =>
    rw [image,← ih]
    constructor
    · rintro ⟨a,b,ha,hb,p⟩
      rw [← F.inj _ _ _ ha c.1,← F.inj _ _ _ hb c.2]
      exact p
    · exact fun p => ⟨_,_,c.1,c.2,p⟩

variable {B : Cell} {A T : Source B} {R V : Ranges} {j : Rod}

/-- A surviving tooth is specified by ordinary upstream geometric steps,
including non-discard of the tooth, with no stamp or tracking hypothesis. -/
inductive Survives (j : Rod) (A : Source B) (R : Ranges) :
    Source B → Ranges → List Change → Prop
  | start : Survives j A R A R []
  | step {T U : Source B} {V W : Ranges} {fs : List Change} {N : Layout B}
      {G : Lax610153.Children.Family T N}
      {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
      {ι : Type} {S : ι → Segment} {t : State ι} {d : ℕ}
      (old : Survives j A R T V fs)
      (geo : GeometricStep S t d G U H J K)
      (keep : T.D ⊆ U.D) (marks : T.M ⊆ U.M) (ok : j ∉ discarded U)
      (bd : Bounded G H J K V W) :
      Survives j A R U W (fromChange bd :: fs)

theorem Survives.carries (h : Survives j A R T V fs) (a : ActualEdge A R j e) :
    ∃ f, ActualEdge T V j f ∧ CarriesEdge fs e f := by
  induction h with
  | start => exact ⟨e,a,.start⟩
  | step _ geo keep marks ok bd ih =>
    obtain ⟨x,ax,history⟩ := ih
    obtain ⟨f,af,sent⟩ := ax.transfer geo keep marks ok bd
    exact ⟨f,af,.step history sent⟩

theorem Survives.retained (h : Survives j A R T V fs) (a : ActualEdge A R j e)
    (b : ActualEdge T V j f) (σ : Stamps m) :
    through σ fs f = σ e ∧ through σ fs f.swap = σ e.swap ∧
    ∀ M : Family s, image (protectedPairs M) fs f.1 f.2 ↔
      represented A R (protectedPairs M) j := by
  obtain ⟨g,hg,c⟩ := h.carries a
  have eq := hg.unique b
  subst g
  exact ⟨c.read σ,c.swap.read σ,fun M => (c.image_iff (protectedPairs M)).trans
    a.represented_iff.symm⟩

open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round
variable {J : Type} {n : ℕ} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {plan : Plan J ℝ m L}
    (Q : Round plan) (U : Displays plan) {l : Label J m n}

/-- A native return retains its installed stamp. The same lookup works
for every version and for both traversal orientations. -/
theorem Survives.physical (h : Survives j A R T V fs) (a : ActualEdge A R j e)
    (birth : ReturnAt plan l e) :
    ∃ f, ActualEdge T V j f ∧
      through (Q.physicalStamp U) fs f = some (Q.birthStamp U l e) ∧
      through (Q.physicalStamp U) fs f.swap = some (Q.birthStamp U l e) ∧
      ∀ M : Family s, represented A R (protectedPairs M) j ↔
        image (protectedPairs M) fs f.1 f.2 := by
  obtain ⟨f,b,c⟩ := h.carries a
  refine ⟨f,b,?_,?_,fun M => a.represented_iff.trans (c.image_iff (protectedPairs M)).symm⟩
  · rw [c.read,Q.physicalStamp_return U birth]
  · rw [c.swap.read,Q.physicalStamp_swap,Q.physicalStamp_return U birth]

/-- Reversal also preserves absence. This fact holds for arbitrary panel
transfers, without choosing witnesses for the old or new copies. -/
theorem through_swap (symm : ∀ e, σ e.swap = σ e) (fs : List Change) (f : Tick × Tick) :
    through σ fs f.swap = through σ fs f := by
  induction fs generalizing f with
  | nil => exact symm f
  | cons F fs ih =>
    rw [through,pull,pull]
    simp only [Prod.fst_swap,Prod.snd_swap]
    cases prior F f.1 with
    | none => cases prior F f.2 <;> rfl
    | some x =>
      cases prior F f.2 with
      | none => rfl
      | some y => exact ih (x,y)

/-- Two observations in different versions may have independently chosen
source edges and directions. A common transferred edge forces agreement
of the original winner families and physical labels. -/
theorem physical_agree {e' f' : Tick × Tick} {l' : Label J m n}
    (first : CarriesEdge fs e f) (second : CarriesEdge fs e' f')
    (u : ReturnAt plan l e) (v : ReturnAt plan l' e')
    (same : f' = f ∨ f' = f.swap) : Q.birthStamp U l e = Q.birthStamp U l' e' := by
  have eq : through (Q.physicalStamp U) fs f = through (Q.physicalStamp U) fs f' := by
    rcases same with rfl | rfl
    · rfl
    · exact (through_swap (Q.physicalStamp_swap U) fs _).symm
  rw [first.read,second.read,Q.physicalStamp_return U u,Q.physicalStamp_return U v] at eq
  exact Option.some.inj eq

end MISR.Integration.Destination.Native.Birth
