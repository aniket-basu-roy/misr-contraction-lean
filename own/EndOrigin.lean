module
public import EndGraph

/-! # The actual return graph on a newly installed cyclic strip

No restriction to marked coordinates occurs in the proof. The chosen
return direction may start at either end of the physical list.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] [LT X] {m i : Nat} {S : Strip X P X}

namespace Book.Graph
variable {D : Book m i S} {R : ReturnMap X} {p : Bool} (g : D.Graph R p)
include g

theorem reverse {H : ReturnMap X}
    (l : ∀ x, R.dom x → H.dom (R.rho x) ∧ H.rho (R.rho x) = x)
    (r : ∀ y, H.dom y → R.dom (H.rho y) ∧ R.rho (H.rho y) = y) :
    D.Graph H (!p) := by
  constructor
  · intro y hy
    have hv := g.1 _ (r y hy).1
    rw [(r y hy).2] at hv
    exact hv.symm
  intro e
  rw [g.2,Bool.not_not]
  constructor
  · rintro ⟨x,hx,a⟩
    exact ⟨_,(l x hx).1,by rw [(l x hx).2]; exact a.symm⟩
  · rintro ⟨y,hy,a⟩
    exact ⟨_,(r y hy).1,by rw [(r y hy).2]; exact a.symm⟩

end Book.Graph

variable {N : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {D : Book m i (G.rows s)}
    {R : ReturnMap X} {p : Bool} (g : D.Graph R p)

omit [LT X] in
theorem tip_mem_iff {V : X → Prop} {x : X} (b : Bool) (h : (G.rows s).dom x) :
    EndIn (G.rows s) V ((G.rows s).tip b x) ↔ V x := by
  constructor
  · rintro ⟨y,q,v,d,eq⟩
    have t := G.terminal_row (s:=s) (r:=q) d
    rw [eq] at t
    rwa [← (G.row_unique t (G.terminal_row (s:=s) (r:=b) h)).2.2]
  · exact fun v => ⟨x,b,v,h,rfl⟩

include g in
/-- Both parameters are recovered from the actual physical endpoints.
The reverse implication applies even when both tip rows coincide. -/
theorem Book.Graph.arc_iff (V : X → Prop) (e : Edge P X) :
    D.turn e ∧ D.Arc V e ↔ ∃ x, R.cut V x ∧
    (e = ((G.rows s).tip p x, (G.rows s).tip (!p) (R.rho x)) ∨
     e = ((G.rows s).tip (!p) (R.rho x), (G.rows s).tip p x)) := by
  constructor
  · rintro ⟨turn,inner|⟨_,ends⟩⟩
    · exact False.elim (Bool.false_ne_true ((D.cold e
        ⟨_,trivial,inner.choose_spec.2.1,inner.choose_spec.2.2⟩).symm.trans (D.hot e turn)))
    obtain ⟨x,hx,w⟩ := (g.2 _).mp turn
    refine ⟨x,⟨hx,?_,?_⟩,w⟩
    · apply (tip_mem_iff p (g.1 x hx).1).mp
      apply ends
      rcases w with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    · apply (tip_mem_iff (!p) (g.1 x hx).2).mp
      apply ends
      rcases w with rfl|rfl
      · exact .inr rfl
      · exact .inl rfl
  · rintro ⟨x,hx,rfl|rfl⟩
    · exact ⟨g.forward hx.1,g.restricted hx⟩
    · refine ⟨g.backward hx.1,.inr ⟨g.backward hx.1,?_⟩⟩
      rintro z (rfl|rfl)
      · exact ⟨_,_,hx.2.2,(g.1 x hx.1).2,rfl⟩
      · exact ⟨_,_,hx.2.1,(g.1 x hx.1).1,rfl⟩

end MISR.Walk.Overlay.Cyclic

namespace MISR.Walk.Marked.Charts
open Overlay Overlay.Cyclic Lean.Grind
variable {X P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (ts : List {t // H.cell s t}) (res : Fin m)

noncomputable def directReturn : ReturnMap X where
  dom := A.ready c ts res
  rho := A.swapAddress true
  convex := (A.restricted_return c ts res).1
  orient := .inl fun _ _ u v => (A.swap_order c ts res (u true) (v true)).mpr
  inj x y u v eq := by
    have f := (A.restricted_return c ts res).2.2.1
    rw [← (f _ u).2,← (f _ v).2,eq]
  image := by
    rintro x y z ⟨a,u,rfl⟩ ⟨b,v,rfl⟩ xy yz
    have hy := A.target_convex_install c ts res (A.ready_into c ts res u) (A.ready_into c ts res v) xy yz
    exact ⟨_,(A.restricted_return c ts res).2.2.2.1 _ hy⟩

noncomputable def inverseReturn : ReturnMap X where
  dom := A.targetDomain c ts res
  rho := A.swapAddress false
  convex := A.target_convex_install c ts res
  orient := .inl fun _ _ u v => (A.swap_order c ts res u.1 v.1).mpr
  inj x y u v eq := by
    have f := (A.restricted_return c ts res).2.2.2.1
    rw [← (f _ u).2,← (f _ v).2,eq]
  image := by
    rintro x y z ⟨a,u,rfl⟩ ⟨b,v,rfl⟩ xy yz
    have hy := (A.restricted_return c ts res).1 (A.ready_back c ts res u) (A.ready_back c ts res v) xy yz
    exact ⟨_,(A.restricted_return c ts res).2.2.1 _ hy⟩

end MISR.Walk.Marked.Charts

namespace MISR.Walk.Overlay.Plan.Round
open Cyclic Marked Opened Lean.Grind
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
    (a : Label J m N) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : Complete X) (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res) (k : Fin m)
    (hk : (B.pending a.1).InternalAt a.2 k)

/-- Recover the return map from the book used by the installing round.
The guard is the entire joint reservation, independent of marks. -/
theorem origin_graph :
    (R.originBook a A c ts res eq k hk).Graph (A.directReturn c ts res) (a.2 k false).2 := by
  let S := R.primitive k a
  let p := (a.2 k false).2
  have both (t : X) : A.ready c ts res t ↔ Both (B:=B) a t := by
    rw [Both,eq]; rfl
  have live (t : X) (ht : A.ready c ts res t) : S.dom t ∧ S.dom (A.swapAddress true t) := by
    rw [show S = R.primitive k a from rfl,R.primitive_dom k hk,R.primitive_dom k hk,eq]
    exact ⟨ht false,(A.ready_into c ts res ht).1⟩
  have left (t : X) (ht : A.ready c ts res t) :
      S.tip p t = (B.pending a.1).pair.tip false t := R.tip k (.inl a) false (live _ ht).1
  have right (t : X) (ht : A.ready c ts res t) :
      S.tip (!p) (A.swapAddress true t) = (B.pending a.1).pair.tip true t :=
    A.return_tip c ts res hk ht
  refine ⟨live,?_⟩
  intro e
  change ReturnAt B a e ↔ ∃ t, A.ready c ts res t ∧
    (e = (S.tip p t, S.tip (!p) (A.swapAddress true t)) ∨
     e = (S.tip (!p) (A.swapAddress true t), S.tip p t))
  constructor
  · rintro ⟨t,r,h,u,v⟩
    have ht := (both t).mpr h
    refine ⟨t,ht,?_⟩
    rw [left t ht,right t ht]
    cases r
    · exact .inl (Prod.ext u.symm v.symm)
    · exact .inr (Prod.ext u.symm v.symm)
  · rintro ⟨t,h,w⟩
    rw [left _ h,right _ h] at w
    rcases w with rfl|rfl
    · exact ⟨t,false,(both t).mp h,rfl,rfl⟩
    · exact ⟨t,true,(both t).mp h,rfl,rfl⟩

theorem origin_graph_either (p : Bool) :
    ∃ F : ReturnMap X, (R.originBook a A c ts res eq k hk).Graph F p := by
  have g := R.origin_graph a A c ts res eq k hk
  by_cases e : p = (a.2 k false).2
  · subst p
    exact ⟨_,g⟩
  have other : p = (!(a.2 k false).2) := by
    cases p <;> cases h : (a.2 k false).2 <;> simp_all
  rw [other]
  exact ⟨A.inverseReturn c ts res,g.reverse (A.restricted_return c ts res).2.2.1
    (A.restricted_return c ts res).2.2.2.1⟩

end MISR.Walk.Overlay.Plan.Round

