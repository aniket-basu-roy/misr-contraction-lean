module
public import ExtraTrClock
@[expose] public section

/-! At a fresh installation both terminal slots of every parameter are
reserved. Their addresses in the pending map may be different. The
missing partner of a singly reserved address is used only for the
itinerary clock, never added to the native book. -/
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

def HasEnds (P : Plan J ℝ m G) (a : Label J m l) (S : Physical) :=
  ∃ q : Bool, ∀ t, S.dom t →
    (∃ x, (P.batch a).reserve q x ∧ S.tip true t = (P.pending a.1).pair.tip q x) ∧
    (∃ y, (P.batch a).reserve (!q) y ∧ S.tip false t = (P.pending a.1).pair.tip (!q) y)

theorem primitive_ends (R : Round P) (hk : (P.pending a.1).InternalAt a.2 k) :
    HasEnds P a (R.primitive k a) := by
  let b := (a.2 k false).2
  let T := R.primitive k a
  let H := P.pending a.1
  have ends (t) (ht : T.dom t) :
      ((P.batch a).reserve false t ∧ T.tip b t = H.pair.tip false t) ∧
      ∃ y, (P.batch a).reserve true y ∧ T.tip (!b) t = H.pair.tip true y := by
    have mem := (R.primitive_dom k hk t).mp ht
    obtain ⟨y,hy,cross⟩ := R.closes a k hk false t mem
    have cell := ((P.batch a).closed false _ mem).1
    have eq := (H.far_across a.2 k false cell).same cross
    rw [H.far_tip a.2 k false cell] at eq
    refine ⟨⟨mem,R.tip k (.inl a) false ht⟩,y,hy,?_⟩
    change ((G k.val).rows (a.2 k false).1).tip (!(a.2 k false).2)
      (H.rowEval a.2 k false t) = _
    rw [H.rowEval_eq k false cell]
    exact eq
  cases e : b with
  | true =>
    refine ⟨false,fun t ht => ?_⟩
    obtain ⟨⟨ht',z⟩,y,hy,w⟩ := ends t ht
    rw [e] at z w
    exact ⟨⟨t,ht',z⟩,y,hy,w⟩
  | false =>
    refine ⟨true,fun t ht => ?_⟩
    obtain ⟨⟨ht',z⟩,y,hy,w⟩ := ends t ht
    rw [e] at z w
    exact ⟨⟨y,hy,w⟩,t,ht',z⟩

theorem before_of_ends {D : Book m i (L.rows j)} (common : Common L r)
    (live : ∃ t, (L.rows j).dom t) (shift : Fin s)
    (ends : HasEnds P a (L.rows j)) (graph : D.turn = ReturnAt P a)
    (pending : ∀ x, (P.pending a.1).pair.dom x →
      r.P ((P.pending a.1).pair.tip false x) ((P.pending a.1).pair.tip true x)) :
    ∃ d : BeforeTrim s D, piecewise d.h ∧ d.Exact ∧ d.shift = shift := by
  obtain ⟨q,ends⟩ := ends
  apply before_of_full common live shift
  intro t ht
  let H := P.pending a.1
  obtain ⟨⟨x,hx,ex⟩,_,_,ey⟩ := ends t ht
  have cx := ((P.batch a).closed q x hx).1
  refine ⟨H.pair.tip (!q) x,?_,?_,?_⟩
  · rw [ex]
    cases q
    · exact pending _ cx.1
    · exact r.pairs.reverse _ _ (pending _ cx.1)
  · rw [ey]
    exact ⟨rfl,rfl⟩
  · intro v hv
    obtain ⟨y,hy,ev⟩ := (ends v hv).2
    rw [graph]
    constructor
    · rintro ⟨z,b,both,f,g⟩
      have cz := ((P.batch a).closed b z (both b)).1
      obtain ⟨_,rfl,rfl⟩ := P.identify (a:=a) (b:=a) cz cx (f.trans ex)
      exact g.symm
    · intro eq
      have cy := ((P.batch a).closed (!q) y hy).1
      have yx := (P.identify (a:=a) (b:=a) cy cx (ev.symm.trans eq)).2.2
      subst y
      refine ⟨x,q,?_,ex.symm,eq.symm⟩
      intro b
      rcases Bool.eq_or_eq_not b q with h|h
      · rwa [h]
      · rwa [h]

end MISR.Integration.Destination.Native.Render
