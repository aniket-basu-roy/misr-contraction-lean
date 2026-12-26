module
public import PhaseResult
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Predecessor Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone)
open Birth (Change Stamps CarriesEdge)
variable {s m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {A C : Cycle s} {T U : Change} {F : Lax610153.Walks.System}
    {X W : Set ℝ} {fs : List Change} {x y : Tick} {e f : Tick × Tick}
    {u v w : Word Tick}

def unitChange : Change where
  send := some
  inj := fun _ _ _ a b => Option.some.inj (a.trans b.symm)
  level := by rintro z v a b p q; cases p; cases q; exact id

def after (T U : Change) : Change where
  send z := (T.send z).bind U.send
  inj := by
    intro a b c h k
    obtain ⟨a',p,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b',r,t⟩ := Option.bind_eq_some_iff.mp k
    have := U.inj _ _ _ q t
    subst b'
    exact T.inj _ _ _ p r
  level := by
    intro a b c d h k e
    obtain ⟨a',p,q⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b',r,t⟩ := Option.bind_eq_some_iff.mp k
    exact T.level _ _ _ _ p r (U.level _ _ _ _ q t e)

def chain : List Change → Change
  | [] => unitChange
  | T :: ts => after (chain ts) T

theorem compose {a b c : Tick} (h : T.send a = some b) (k : U.send b = some c) :
    (after T U).send a = some c := Option.bind_eq_some_iff.mpr ⟨_,h,k⟩

theorem physical :
    Sent (chain fs).send e f ↔ CarriesEdge fs e f := by
  constructor
  · induction fs generalizing f with
    | nil =>
      rintro ⟨a,b⟩
      have eq : e = f := Prod.ext (Option.some.inj a) (Option.some.inj b)
      exact eq ▸ CarriesEdge.start
    | cons head tail ih =>
      intro h
      obtain ⟨x,u,v⟩ := Option.bind_eq_some_iff.mp h.1
      obtain ⟨y,p,q⟩ := Option.bind_eq_some_iff.mp h.2
      exact .step (ih (f:=(x,y)) ⟨u,p⟩) ⟨v,q⟩
  · intro h
    induction h with
    | start => exact ⟨rfl,rfl⟩
    | step _ c ih => exact ⟨compose ih.1 c.1,compose ih.2 c.2⟩

theorem composeWord (h : Carries T.send u v) (k : Carries U.send v w) :
    Carries (after T U).send u w := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => cases w <;> exact k
    | cons => contradiction
  | cons e u ih =>
    cases v with
    | nil => contradiction
    | cons f v =>
      cases w with
      | nil => contradiction
      | cons g w => exact ⟨compose h.1 k.1,compose h.2.1 k.2.1,ih h.2.2 k.2.2⟩

theorem factorWord (h : Carries (after T U).send u w) :
    ∃ v, Carries T.send u v ∧ Carries U.send v w := by
  induction u generalizing w with
  | nil => cases w with
    | nil => exact ⟨[],trivial,trivial⟩
    | cons => contradiction
  | cons e u ih =>
    cases w with
    | nil => contradiction
    | cons g w =>
      obtain ⟨a,p,q⟩ := Option.bind_eq_some_iff.mp h.1
      obtain ⟨b,r,t⟩ := Option.bind_eq_some_iff.mp h.2.1
      obtain ⟨v,l,k⟩ := ih h.2.2
      exact ⟨(a,b)::v,⟨p,r,l⟩,⟨q,t,k⟩⟩

theorem sent_unique (h : Sent T.send e f) {d : Tick × Tick} (k : Sent T.send d f) :
    e = d := Prod.ext (T.inj _ _ _ h.1 k.1) (T.inj _ _ _ h.2 k.2)

theorem unitWord (u : Word Tick) : Carries unitChange.send u u := by
  induction u with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl,rfl,ih⟩

end MISR.Integration.Destination.Native.Reseal
