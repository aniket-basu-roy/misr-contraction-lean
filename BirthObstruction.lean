module
public import BirthWidth
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Ready protectedPairs)
open Lax610153.Subdivision Lax610153.Transfer Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} {M : Family s} {F : Lax610153.Walks.System}
    {rows : Rows m i L M} {P : Versions m} {label : ℕ} {x y : Tick}

def NoMovingTurn (rows : Rows m i L M) (F : Lax610153.Walks.System) (x y : Tick) :=
  ∀ p : Slice s, ∀ hc : p.1 ∈ M.rings, Moving p → ¬Gap F p →
    ∀ a b, F a x → F b y → piece p a b → (rows p.1 hc).book.F (a,b) = false

theorem tracked_iff (reg : ∀ C ∈ M.rings, Regular C)
    (short : ∀ C hc, Narrow (rows C hc).book) (lt : m < s) :
    Tracked rows F x y P label ↔ moved F (protectedPairs M) x y ∧ NoMovingTurn rows F x y := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro p hc mv ng a b ax by' e
    apply Bool.eq_false_iff.mpr
    intro hot
    obtain ⟨o,_⟩ := h.2 p hc mv ng a b ax by' e hot
    exact no_origin mv (reg _ hc) (short _ hc) lt ⟨o⟩
  · rintro ⟨edge,safe⟩
    refine ⟨edge,?_⟩
    intro p hc mv ng a b ax by' e _ hot
    exact (Bool.false_ne_true ((safe p hc mv ng a b ax by' e).symm.trans hot)).elim

theorem opened_cold_iff {D : Set (Slice s)} {Z : Split F D} {div : Division M.rings F D}
    (fit : Fitted rows div Z) {p : Slice s} (hp : p ∈ openedSet F D)
    (mv : Moving p) (ng : ¬Gap F p) (reg : Regular p.1)
    (short : Narrow (rows p.1 (div.parent _ hp.1)).book) (lt : m < s)
    (e : piece p x y) :
    kept p (Z.cell p) x y ↔ (rows p.1 (div.parent _ hp.1)).book.F (x,y) = false := by
  rcases fit p hp with ⟨g,_⟩|⟨_,⟨o,_⟩|⟨_,fallback⟩⟩
  · exact (ng g).elim
  · exact (no_origin mv reg short lt ⟨o⟩).elim
  · exact fallback _ _ e

theorem no_charge_if_tracked {D : Set (Slice s)} {Z : Split F D} {div : Division M.rings F D}
    (why : Classified F D) (fit : Fitted rows div Z)
    (mf : Lax610153.Copies.PartialMatching F)
    (reg : ∀ C ∈ M.rings, Regular C)
    (short : ∀ C hc, Narrow (rows C hc).book) (lt : m < s)
    (data : Tracked rows F x y P label) :
    protectedPairs (Z.next M) x y := by
  by_contra lost
  obtain ⟨p,hp,mv,ng,a,b,ax,by',e,hot,_⟩ := deletion why fit mf data.1 lost
  have cold := ((tracked_iff reg short lt).mp data).2 p (div.parent _ hp.1) mv ng a b ax by' e
  exact Bool.false_ne_true (cold.symm.trans hot)

theorem scale_lt {k : ℕ} (hk : 0 < k) : MISR.Integration.m k < MISR.Integration.s k := by
  have h : 1 < MISR.Integration.m k := by unfold MISR.Integration.m; omega
  unfold MISR.Integration.s
  rw [sq]
  simpa only [Nat.mul_one] using (Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_of_lt h))
section
variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k q b z : ℕ} {r : Record A (MISR.Integration.m k) (MISR.Integration.s k)}
    {u : Record T (MISR.Integration.m k) (MISR.Integration.s k)}
    {Layers : ℕ → Space n mate} {C : Family (MISR.Integration.s k)}
    {v : Fin (MISR.Integration.m k)}
    {rows : Rows (MISR.Integration.m k) v.val (Layers v.val) C}
    {h : Bounded G H J K r.R u.R}
    {Y : Space (capacity k q b) (priorMate r (change G J r.R u.R))}

theorem Realized.turn_loss (out : Realized h v Layers C rows q b Y) (ready : Ready r C z)
    (hk : 0 < k) (small : ∀ C hc, Narrow (rows C hc).book) :
    let F := change G J r.R u.R
    ∃ D, ∃ div : Division C.rings F D, Classified F D ∧
      ∀ p, ∀ hp : p ∈ openedSet F D, ¬ Gap F p →
        ∀ a b x y, F a x → F b y → piece p a b →
        (Y.offer [(x,y)] ↔ (rows p.1 (div.parent _ hp.1)).book.F (a,b) = false) := by
  obtain ⟨D,Z,div,why,fit,exactly,_⟩ := out.exact ready
  refine ⟨D,div,why,?_⟩
  intro p hp ng a b x y ax by' e
  exact (exactly p hp a b x y ax by' e).trans
    (opened_cold_iff fit hp ((why p hp).resolve_right ng) ng
      (ready.cycles.regular _ (div.parent _ hp.1)) (small _ _) (scale_lt hk) e)
end
end MISR.Integration.Destination.Native
