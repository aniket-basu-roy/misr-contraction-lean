module
public import PhaseResult
@[expose] public section

/-! Transport the physical edge table along the two upstream endpoint
relations. No new record can be fabricated when either preimage is absent. -/
namespace MISR.Integration.Destination.Native.Stamp
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Required
open Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement Lax610153.Update
open Lax610153.Spines Lax610153.Combs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Birth

abbrev Relation := Lax610153.Walks.System
abbrev Value (m : ℕ) := Versions m × ℕ
abbrev Pair := Tick × Tick
def Links (F : Relation) (e f : Pair) := F e.1 f.1 ∧ F e.2 f.2
def orient (r : Bool) (e : Pair) := if r then e.swap else e
def Residue {m : ℕ} (w : Value m) := w.1.atIdx (w.2 % w.1.size)
def Reads {m : ℕ} (σ : Stamps m) (e : Pair) (w : Value m) :=
  ∀ r : Bool, σ (orient r e) = some w
def Charged {m : ℕ} (σ : Stamps m) (e : Pair) (v : ℕ) :=
  ∃ w, σ e = some w ∧ 0 < w.1.size ∧ Residue w = v

variable {m : ℕ} {F : Relation} {e f : Pair} {w : Value m} {σ : Stamps m}

theorem Links.orient (a : Links F e f) (r : Bool) :
    Links F (Stamp.orient r e) (Stamp.orient r f) := by
  cases r
  · exact a
  · exact ⟨a.2,a.1⟩

theorem Links.unique (h : Lax610153.Copies.PartialMatching F) {g : Pair}
    (a : Links F e f) (b : Links F e g) : f = g :=
  Prod.ext (h.1 _ _ _ a.1 b.1) (h.1 _ _ _ a.2 b.2)

theorem Links.inverse_unique (h : Lax610153.Copies.PartialMatching F) {g : Pair}
    (a : Links F e f) (b : Links F g f) : e = g :=
  Prod.ext (h.2 _ _ _ a.1 b.1) (h.2 _ _ _ a.2 b.2)

theorem Links.moved_iff (h : Lax610153.Copies.PartialMatching F)
    (a : Links F e f) (U : Relation) : moved F U f.1 f.2 ↔ U e.1 e.2 := by
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    rw [← h.2 _ _ _ hx a.1,← h.2 _ _ _ hy a.2]
    exact hxy
  · exact fun hxy => ⟨_,_,a.1,a.2,hxy⟩

noncomputable def backAt (F : Relation) := lookup (fun y x => F x y)

theorem backAt_iff (h : Lax610153.Copies.PartialMatching F) (x y : Tick) :
    backAt F y = some x ↔ F x y :=
  lookup_iff (R:=fun y x => F x y) ⟨h.2,h.1⟩ y x

noncomputable def push (F : Relation) (σ : Stamps m) : Stamps m := fun f =>
  (backAt F f.1).bind fun x => (backAt F f.2).bind fun y => σ (x,y)

theorem push_eq (h : Lax610153.Copies.PartialMatching F) (a : Links F e f) :
    push F σ f = σ e := by
  rw [push,(backAt_iff h _ _).mpr a.1,(backAt_iff h _ _).mpr a.2]
  rfl

theorem push_iff (h : Lax610153.Copies.PartialMatching F) :
    push F σ f = some w ↔ ∃ e, Links F e f ∧ σ e = some w := by
  constructor
  · intro hit
    obtain ⟨x,hx,hy⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y,hy,hw⟩ := Option.bind_eq_some_iff.mp hy
    exact ⟨(x,y),⟨(backAt_iff h _ _).mp hx,(backAt_iff h _ _).mp hy⟩,hw⟩
  · rintro ⟨e,mapped,hw⟩
    exact (push_eq h mapped).trans hw

theorem Reads.push (a : Reads σ e w) (h : Lax610153.Copies.PartialMatching F)
    (l : Links F e f) : Reads (Stamp.push F σ) f w :=
  fun r => (push_eq h (l.orient r)).trans (a r)

theorem Reads.charged_iff (a : Reads σ e w) (pos : 0 < w.1.size) (r : Bool) (v : ℕ) :
    Charged σ (orient r e) v ↔ Residue w = v := by
  constructor
  · rintro ⟨u,hu,_,hv⟩
    rw [Option.some.inj ((a r).symm.trans hu)]
    exact hv
  · exact fun hv => ⟨w,a r,pos,hv⟩

variable {B : Cell} {A T : Source B} {R V : Ranges} {j : Rod}
    {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {ι : Type} {S : ι → Segment} {t : State ι} {d : ℕ}

theorem push_change (bd : Bounded G H J K R V) :
    push (change G J R V) σ = pull (fromChange bd) σ := by
  have priorEq : backAt (change G J R V) = prior (fromChange bd) := by
    funext y
    have same (x : Tick) : backAt (change G J R V) y = some x ↔
        prior (fromChange bd) y = some x :=
      (backAt_iff bd.transfer x y).trans ((change_iff bd x y).symm.trans prior_iff.symm)
    cases ha : backAt (change G J R V) y with
    | some x => exact ((same x).mp ha).symm
    | none =>
      cases hb : prior (fromChange bd) y with
      | none => rfl
      | some x => exact ha.symm.trans ((same x).mpr hb)
  unfold push pull
  rw [priorEq]

theorem actual_step (geo : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (bd : Bounded G H J K R V) (a : ActualEdge A R j e) :
    ∃! f, ActualEdge T V j f ∧ Links (change G J R V) e f := by
  obtain ⟨g,b,h⟩ := a.transfer geo keep marks ok bd
  exact ⟨g,⟨b,(change_iff bd _ _).mp h.1,(change_iff bd _ _).mp h.2⟩,
    fun _ v => v.1.unique b⟩

theorem actual_change (geo : GeometricStep S t d G T H J K)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M) (ok : j ∉ discarded T)
    (bd : Bounded G H J K R V) (a : ActualEdge A R j e) (b : ActualEdge T V j f) :
    Links (change G J R V) e f ∧
    ∀ r, push (change G J R V) σ (orient r f) = σ (orient r e) := by
  obtain ⟨g,⟨bg,link⟩,_⟩ := actual_step geo keep marks ok bd a
  rw [bg.unique b] at link
  exact ⟨link,fun r => push_eq bd.transfer (link.orient r)⟩

end MISR.Integration.Destination.Native.Stamp
