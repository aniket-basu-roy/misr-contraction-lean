module
public import BirthHistory
public import BirthRebuild
public import BirthTurn
public import BirthObstruction
@[expose] public section

/-! Mixed histories. A rebuild may install arbitrarily many other pairs,
and a panel change may forget pairs outside the surviving tooth. -/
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
variable {m n : ℕ} {J : Type} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {p : Plan J ℝ m L}
    (Q : Round p) (U : Displays p) {e : Tick × Tick}

/-- Give each new return its own record. All other records stay in place. -/
noncomputable def update (σ : Stamps m) : Stamps m := fun f =>
  match Q.physicalStamp U f with
  | some w => some w
  | none => σ f

theorem noRebirth (h : mate e.1 = some e.2) : Q.physicalStamp U e = none := by
  have no : ¬ ∃ a, ReturnAt p a e := by
    rintro ⟨a,ret⟩
    exact Bool.false_ne_true ((Q.flag_old _ _ h).symm.trans (Q.return_flag ret))
  rw [Round.physicalStamp,dif_neg no]

theorem update_old (σ : Stamps m) (h : mate e.1 = some e.2) :
    update Q U σ e = σ e := by
  rw [update,noRebirth Q U h]

theorem new_pair {a : Label J m n} (h : ReturnAt p a e) :
    Q.next e.1 = some e.2 :=
  Q.added ((Q.flag_iff _ _).mp (Q.return_flag h))

variable {B : Cell}

/-- The compatibility condition at a panel is inclusion of the old common
matching in the upstream pairing. It mentions no phase data. -/
inductive Trace (j : Rod) (m : ℕ) (A : Source B) (R : Ranges)
    (initial : Tick → Option Tick) (σ : Stamps m) :
    Source B → Ranges → (Tick → Option Tick) → Stamps m → Prop where
  | start : Trace j m A R initial σ A R initial σ
  | rebuild {T : Source B} {V : Ranges} {mate : Tick → Option Tick} {τ : Stamps m}
      {J : Type} {n N : ℕ} {L : ℕ → Space n mate} {plan : Plan J ℝ m L}
      (old : Trace j m A R initial σ T V mate τ)
      (Q : Round plan) (U : Displays plan) {out : ℕ → Space N Q.next}
      (built : Q.Packed (Q.table U) out) :
      Trace j m A R initial σ T V Q.next (update Q U τ)
  | panel {T T' : Source B} {mate : Tick → Option Tick} {τ : Stamps m}
      {N : Layout B} {G : Lax610153.Children.Family T N}
      {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
      {ι : Type} {S : ι → Segment} {t : State ι} {d s : ℕ}
      {r : Record T m s} {u : Record T' m s}
      (old : Trace j m A R initial σ T r.R mate τ)
      (geo : GeometricStep S t d G T' H J K)
      (keep : T.D ⊆ T'.D) (marks : T.M ⊆ T'.M) (ok : j ∉ discarded T')
      (bd : Bounded G H J K r.R u.R)
      (common : ∀ x y, mate x = some y → r.P x y) :
      Trace j m A R initial σ T' u.R (lookup (moved (change G J r.R u.R) r.P))
        (pull (fromChange bd) τ)

variable {j : Rod} {A T : Source B} {R V : Ranges}
    {initial final : Tick → Option Tick} {σ τ : Stamps m}

theorem Trace.read (history : Trace j m A R initial σ T V final τ)
    (a : ActualEdge A R j e) (ab : initial e.1 = some e.2) (ba : initial e.2 = some e.1) :
    ∃ f, ActualEdge T V j f ∧ final f.1 = some f.2 ∧ final f.2 = some f.1 ∧
      τ f = σ e ∧ τ f.swap = σ e.swap := by
  induction history with
  | start => exact ⟨e,a,ab,ba,rfl,rfl⟩
  | rebuild _ W D _ ih =>
    obtain ⟨f,af,x,y,h,g⟩ := ih
    exact ⟨f,af,W.old x,W.old y,(update_old W D _ x).trans h,
      (update_old (e:=f.swap) W D _ y).trans g⟩
  | @panel T T' mate τ N G H J K ι S t d s r u _ geo keep marks ok bd common ih =>
    obtain ⟨f,af,x,y,h,g⟩ := ih
    obtain ⟨b,ab,sent⟩ := af.transfer geo keep marks ok bd
    have rev : Sent (fromChange bd).send f.swap b.swap := ⟨sent.2,sent.1⟩
    have pair := moved_matching bd.transfer r.pairs
    exact ⟨b,ab,(lookup_iff pair.matching _ _).mpr
      ((sent_moved_iff bd sent).mpr (common _ _ x)),(lookup_iff pair.matching _ _).mpr
      ((sent_moved_iff bd rev).mpr (common _ _ y)),(pull_sent sent).trans h,(pull_sent rev).trans g⟩
end MISR.Integration.Destination.Native.Birth
