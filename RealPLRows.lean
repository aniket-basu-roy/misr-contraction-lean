module
public import RealPLClock
public import Lax610153Proofs.PortSigns
public import Lax610153Proofs.ReturnClock
@[expose] public section

/-! Physical signs and affine row clocks come from the common upstream
pairing. Normalize the input by its first row below. -/
namespace MISR.Integration.RealPL
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Bands Lax610153.Orientation Lax610153.Schedules
open Lax610153.Versions Lax610153.Transfer Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Marked
open Destination Destination.Native

variable {B : Cell} {A : Source B} {m s n : ℕ} {mate : Tick → Option Tick}
    {u : Record A m s} {L : Space n mate} {p : PairMap ℝ (Set Cell) ℝ}

/-- Both the incoming and outgoing conventions are accounted for by
the weak order on the corresponding port. -/
def Coherent (u : Record A m s) (σ : PortSigns (Set Cell)) : Prop :=
  ∀ e ∈ entries A.U A.P, σ.sign e.1 (u.R.index e) = sense (A.m e.1) e

private theorem weak (d : Bool) (x y : ℝ) :
    (if d then x ≤ y else y ≤ x) ↔ ¬ before d y x := by
  cases d <;> simp [before]

theorem signed {σ : PortSigns (Set Cell)} (co : Coherent u σ)
    {a b x y : Tick} (ab : u.P a b) (xy : u.P x y) (ax : sameCopy a x) (by' : sameCopy b y) :
    σ.before a x ↔ σ.before y b := by
  unfold PortSigns.before
  rw [weak,weak,ax.1,ax.2]
  exact not_congr (pairing_sign u.table u.range co x y a b xy ab
    ⟨ax.1.symm,ax.2.symm⟩ ⟨by'.1.symm,by'.2.symm⟩)

theorem signed_pair {σ : PortSigns (Set Cell)} (co : Coherent u σ)
    (links : ∀ t, p.dom t → u.P (p.tip false t) (p.tip true t)) : p.SignedBy σ :=
  fun x y hx hy => signed co (links x hx) (links y hy) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

theorem signed_rows {σ : PortSigns (Set Cell)} (co : Coherent u σ)
    (links : ∀ x y, mate x = some y → u.P x y) (L : Space n mate) (j : Fin n) :
    (L.rows j).SignedBy σ := by
  intro i hi x y hx hy
  exact signed co (links _ _ (L.links j x hx i hi).1)
    (links _ _ (L.links j y hy i hi).1) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

/-- Recover clocks even when the original strip was parametrized by
a nonlinear coordinate. The clock argument is its first physical level. -/
theorem row_clock (links : ∀ x y, mate x = some y → u.P x y) (L : Space n mate)
    (j : Fin n) {i : ℕ} (hi : i ≤ (L.rows j).d) :
    ∃ f, Clock f ∧ ∀ t, (L.rows j).dom t →
      f ((L.rows j).level 0 t) = (L.rows j).level i t := by
  let S := L.rows j
  let read (t : ℝ) (z : ℕ) := other (S.entry t z)
  have route (t : ℝ) (ht : S.dom t) : follows u.P i (read t) := by
    intro z hz
    rw [show other (read t (z+1)) = S.entry t (z+1) from twice _]
    exact links _ _ (L.links j t ht z (hz.trans_le hi)).1
  by_cases live : ∃ t, S.dom t
  · obtain ⟨t,ht⟩ := live
    obtain ⟨f,ck,eq⟩ := itinerary_clock u i (read t) (route t ht)
    exact ⟨f,ck,fun v hv => eq _ (route v hv) (fun _ _ => ⟨rfl,rfl⟩)⟩
  · exact ⟨_,id_clock,fun v hv => (live ⟨v,hv⟩).elim⟩

theorem row_pl (links : ∀ x y, mate x = some y → u.P x y) (L : Space n mate)
    (j : Fin n) (first : PLOn (L.rows j).dom ((L.rows j).level 0))
    {i : ℕ} (hi : i ≤ (L.rows j).d) : PLOn (L.rows j).dom ((L.rows j).level i) := by
  obtain ⟨_,clock,eq⟩ := row_clock links L j hi
  exact ((entire clock).comp first ((L.rows j).oriented _ (Nat.zero_le _))
    (fun _ _ => trivial)).congr eq

/-- For the original upstream parametrization, each row is already PL. -/
theorem path_pl {P : Lax610153.Walks.System} {z : Lax610153.Strips.Strip}
    (path : Lax610153.Strips.Path P z) {i : ℕ} (hi : i ≤ z.len)
    (a : Tick) :
    PLOn (fun t => atTime a t ∈ z.start) (fun t => time (z.route (atTime a t) i)) := by
  obtain ⟨f,clock,eq⟩ := path.transport i hi
  have cv : ConvexI (fun t => atTime a t ∈ z.start) := by
    have band := path.interval 0 (Nat.zero_le _)
    have ident : Lax610153.Strips.row z 0 = z.start := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        change z.route v 0 ∈ z.start
        rwa [path.beginAt _ hv]
      · exact fun hx => ⟨x,hx,path.beginAt _ hx⟩
    rw [ident] at band
    exact fun x y z hx hz l r =>
      band.between (atTime a x) hx (atTime a z) hz (atTime a y) ⟨rfl,rfl⟩ l r
  exact (of_clock clock cv).congr (fun t ht => (eq (atTime a t) ht).symm)

end MISR.Integration.RealPL
