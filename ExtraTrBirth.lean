module
public import ExtraTrEnds
public import PartialResult
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Predecessor Lax610153Proofs Lax610153.Schedules
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round
open scoped Classical

variable {B : Cell} {A : Source B} {m s n l : ℕ} {J : Type}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {i : ℕ} {S : Physical} {D : Book m i S}
    {old : Tick → Option Tick} {G : ℕ → Space l old} {P : Plan J ℝ m G}
    {a : Label J m l} {k : Fin m}

variable (R : Round P) (out : ℕ → Space n R.next)
  (prior : ∀ x y, old x = some y → r.P x y)
  (fresh : ∀ i x, (P.pending i).pair.dom x →
    r.P ((P.pending i).pair.tip false x) ((P.pending i).pair.tip true x))

include prior fresh in
theorem next_common (k : Fin m) : Common (out k.val) r := by
  intro x y xy
  rcases R.next_iff.mp xy with h|⟨b,t,q,g,ex,ey⟩
  · exact prior _ _ h
  subst x y
  have e := fresh _ _ (R.resolved_cell g).1
  cases q
  · exact e
  · exact r.pairs.reverse _ _ e

include prior fresh in
/-- Produce the native book, exact PL return and numbering at the same
installed slot. No block closure or preassigned return clock is required. -/
theorem before_installed (U : Displays P) (packed : R.Packed (R.table U) out)
    (hk : (P.pending a.1).InternalAt a.2 k) (keep : R.omitIndex a ≠ k)
    (live : ∃ x, (P.batch a).reserve false x) (shift : Fin s) :
    ∃ v : Fin n, (out k.val).rows v = R.primitive k a ∧
      (out k.val).cyclicWords v = R.table U k a ∧
      ∃ E : Book m k.val ((out k.val).rows v),
        E.Native (out k.val) v ∧ E.turn = ReturnAt P a ∧ E.F = R.flag ∧
        (∀ b, E.system.width b ≤ m) ∧
        (∀ e, E.turn e → ∀ b, R.physicalStamp U e = some (E.system.family b,E.system.label e)) ∧
        ∃ d : BeforeTrim s E, piecewise d.h ∧ d.Exact ∧ d.shift = shift ∧ LocalRows d.cycle := by
  obtain ⟨v,rows,words,E,stored,turn,flag,width,stamp⟩ :=
    R.birth_installed U a k hk out packed keep live
  have ends : HasEnds P a ((out k.val).rows v) := by
    rw [rows]
    exact primitive_ends R hk
  have here : ∃ t, ((out k.val).rows v).dom t := by
    rw [rows]
    obtain ⟨x,hx⟩ := live
    exact ⟨x,(R.primitive_dom k hk _).mpr hx⟩
  have cm := next_common R out prior fresh k
  obtain ⟨d,pl,exactness,eq⟩ := before_of_ends cm here shift ends turn (fresh a.1)
  exact ⟨v,rows,words,E,stored,turn,flag,width,stamp,d,pl,exactness,eq,d.regular cm here⟩

open Lax610153.CyclicStrip Lax610153.Returns

theorem BeforeTrim.Exact.uncut {d : BeforeTrim s D} (g : d.Exact) (u : Fin s)
    {x y : ℝ} (hx : S.dom x) (hy : S.dom y)
    (e : D.turn (S.tip true x,S.tip false y))
    (same : d.h (S.level 0 x) ∈ block d.h d.num s u (S.level 0 x)) :
    Uncut d.cycle u (S.tip true x) (S.tip false y) := by
  have eq := g x y hx hy e
  refine ⟨S.level 0 x,⟨_,⟨x,hx,rfl⟩,rfl⟩,.inl ?_⟩
  refine ⟨forward S x 0,⟨⟨x,hx,rfl⟩,(block_partition_at u _).1⟩,S.d,Nat.lt_succ_self _,
    forward S y 0,⟨⟨y,hy,rfl⟩,?_⟩,0,Nat.zero_lt_succ _,.inr ⟨rfl,eq,rfl⟩,?_,?_⟩
  · change S.level 0 y ∈ block d.h d.num s u (S.level 0 x)
    rwa [eq]
  · rw [d.at_start hx]
    rfl
  · rw [d.at_start hy,forward,twice]
    rfl

end MISR.Integration.Destination.Native.Render
