module
public import StampPush
@[expose] public section

/-! Chains are listed with the newest upstream change first. Partial
matching and the endpoints of every surviving rod are derived from
geometric refinement, independently of any cycle charts or permissions. -/
namespace MISR.Integration.Destination.Native.Stamp
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Required
open Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement Lax610153.Update
open Lax610153.Spines Lax610153.Combs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Birth

variable {m : ℕ} {F : Relation} {fs gs : List Relation} {e f g : Pair}
    {w : Value m} {σ : Stamps m}

noncomputable def along (σ : Stamps m) : List Relation → Stamps m
  | [] => σ
  | F :: fs => push F (along σ fs)

def move (P : Relation) : List Relation → Relation
  | [] => P
  | F :: fs => moved F (move P fs)

inductive Connected : List Relation → Pair → Pair → Prop
  | refl {e : Pair} : Connected [] e e
  | step {e f g : Pair} {F : Relation} {fs : List Relation} (previous : Connected fs e f)
      (mf : Lax610153.Copies.PartialMatching F) (link : Links F f g) : Connected (F :: fs) e g

namespace Connected

theorem append (x : Connected fs e f) (y : Connected gs f g) :
    Connected (gs ++ fs) e g := by
  induction y with
  | refl => exact x
  | step _ mf l ih => exact .step (ih x) mf l

theorem orient (x : Connected fs e f) (r : Bool) :
    Connected fs (Stamp.orient r e) (Stamp.orient r f) := by
  induction x with
  | refl => exact .refl
  | step _ mf l ih => exact .step ih mf (l.orient r)

theorem agrees (x : Connected fs e f) (σ : Stamps m) : along σ fs f = σ e := by
  induction x with
  | refl => rfl
  | step _ mf l ih => rw [along,push_eq mf l,ih]

theorem read (x : Connected fs e f) (a : Reads σ e w) : Reads (along σ fs) f w :=
  fun r => ((x.orient r).agrees σ).trans (a r)

theorem same_origin (x : Connected fs e g) (y : Connected fs f g) : e = f := by
  induction x generalizing f with
  | refl => cases y; rfl
  | step _ mf l ih =>
    cases y with
    | step pre _ other =>
      rw [← l.inverse_unique mf other] at pre
      exact ih pre

theorem move_iff (x : Connected fs e f) (P : Relation) :
    move P fs f.1 f.2 ↔ P e.1 e.2 := by
  induction x with
  | refl => exact Iff.rfl
  | step _ mf l ih => exact (l.moved_iff mf _).trans ih

/-- For example, take I to be membership in the allowed relation of a
chart indexed by the current history. The premise is a local statement
about the new chart at mapped endpoints, without a stamp condition. -/
theorem relay (x : Connected fs e f)
    (I : List Relation → Pair → Option (Value m) → Prop)
    (start : I [] e (σ e))
    (next : ∀ {F : Relation} {rs : List Relation} {a b : Pair} {v},
      Connected rs e a → Lax610153.Copies.PartialMatching F → Links F a b →
      I rs a v → I (F :: rs) b v) : I fs f (along σ fs f) := by
  induction x with
  | refl => exact start
  | step pre mf l ih =>
    rw [along,push_eq mf l]
    exact next pre mf l (ih start next)

end Connected

variable {B : Cell} {A T : Source B} {R V : Ranges} {j : Rod}

/-- The rod need only survive until the last panel used. -/
inductive PanelChain (j : Rod) (A : Source B) (R : Ranges) :
    Source B → Ranges → List Relation → Prop
  | start : PanelChain j A R A R []
  | step {U T : Source B} {Y V : Ranges} {fs : List Relation} {N : Layout B}
      {G : Lax610153.Children.Family U N}
      {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
      {ι : Type} {S : ι → Segment} {t : State ι} {d : ℕ}
      (old : PanelChain j A R U Y fs)
      (geo : GeometricStep S t d G T H J K)
      (keep : U.D ⊆ T.D) (marks : U.M ⊆ T.M) (ok : j ∉ discarded T)
      (bd : Bounded G H J K Y V) :
      PanelChain j A R T V (change G J Y V :: fs)

namespace PanelChain

/-- Induct on the geometry with an independently chosen chart invariant.
I can mention the current panel, its ranges, the list of prior changes,
the physical edge and the record read there. The change of record is
proved internally using the two upstream maps. -/
theorem relay (history : PanelChain j A R T V fs) (a : ActualEdge A R j e)
    (σ : Stamps m)
    (I : Source B → Ranges → List Relation → Pair → Option (Value m) → Prop)
    (start : I A R [] e (σ e))
    (next : ∀ {U T : Source B} {Y V : Ranges} {gs : List Relation}
      {N : Layout B} {G : Lax610153.Children.Family U N}
      {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
      {ι : Type} {S : ι → Segment} {t : State ι} {d : ℕ} {x y : Pair} {v},
      PanelChain j A R U Y gs → GeometricStep S t d G T H J K →
      U.D ⊆ T.D → U.M ⊆ T.M → j ∉ discarded T → Bounded G H J K Y V →
      ActualEdge U Y j x → ActualEdge T V j y → Links (change G J Y V) x y →
      I U Y gs x v → I T V (change G J Y V :: gs) y v) :
    ∃ f, ActualEdge T V j f ∧ Connected fs e f ∧ I T V fs f (along σ fs f) := by
  induction history with
  | start => exact ⟨e,a,.refl,start⟩
  | step old geo keep marks ok bd ih =>
    obtain ⟨x,ax,c,i⟩ := ih
    obtain ⟨y,⟨ay,l⟩,_⟩ := actual_step geo keep marks ok bd ax
    refine ⟨y,ay,.step c bd.transfer l,?_⟩
    erw [along,push_eq bd.transfer l]
    exact next old geo keep marks ok bd ax ay l i

theorem physical (history : PanelChain j A R T V fs) (a : ActualEdge A R j e) :
    ∃! f, ActualEdge T V j f ∧ Connected fs e f := by
  induction history with
  | start => exact ⟨e,⟨a,.refl⟩,fun _ h => h.1.unique a⟩
  | step _ geo keep marks ok bd ih =>
    obtain ⟨x,⟨ax,c⟩,_⟩ := ih
    obtain ⟨y,⟨ay,l⟩,_⟩ := actual_step geo keep marks ok bd ax
    exact ⟨y,⟨ay,.step c bd.transfer l⟩,fun _ h => h.1.unique ay⟩

theorem connect (history : PanelChain j A R T V fs) (a : ActualEdge A R j e)
    (b : ActualEdge T V j f) : Connected fs e f := by
  obtain ⟨x,⟨ax,c⟩,_⟩ := history.physical a
  rw [ax.unique b] at c
  exact c

theorem persists (history : PanelChain j A R T V fs) (a : ActualEdge A R j e)
    (start : Reads σ e w) (pos : 0 < w.1.size) :
    ∃ f, ActualEdge T V j f ∧ Reads (along σ fs) f w ∧
      (∀ r v, Charged (along σ fs) (orient r f) v ↔ Residue w = v) ∧
      (∀ P : Relation, represented T V (move P fs) j ↔ represented A R P j) := by
  obtain ⟨x,⟨ax,c⟩,_⟩ := history.physical a
  have read := c.read start
  exact ⟨x,ax,read,read.charged_iff pos,fun P =>
    ax.represented_iff.trans ((c.move_iff P).trans a.represented_iff.symm)⟩

/-- Recover the older functional presentation and compare every lookup,
including absent preimages outside the transported panel. -/
theorem functional (history : PanelChain j A R T V fs) :
    ∃ gs : List Change, Survives j A R T V gs ∧
      (∀ σ : Stamps m, along σ fs = through σ gs) ∧
      (∀ P, move P fs = image P gs) := by
  induction history with
  | start => exact ⟨[],.start,fun _ => rfl,fun _ => rfl⟩
  | @step U T Y V gs N G H J K ι S t d _ geo keep marks ok bd ih =>
    obtain ⟨xs,same,rec,rel⟩ := ih
    refine ⟨fromChange bd :: xs,.step same geo keep marks ok bd,?_,?_⟩
    · intro σ
      rw [along,rec,through,push_change bd]
    · intro P
      have he : (fun x y => (fromChange bd).send x = some y) = change G J Y V := by
        funext x y
        exact propext (change_iff bd x y)
      rw [move,rel,image,he]

end PanelChain
end MISR.Integration.Destination.Native.Stamp
