module
public import InstallFamily
public import InstallWork

/-!
# The restricted cyclic return on the installed primitive strip

The installed parameter is the original address on the first leg.
A point of the second leg corresponds to the first-leg address of
the same primitive path. This correspondence is increasing even if
the row charts themselves run backwards. Both maps use every point
of the reservations, with the original endpoint conventions.
-/
@[expose] public section
namespace MISR.Walk.Marked.Charts
open Overlay Lean.Grind

variable {X P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (ts : List {t // H.cell s t}) (res : Fin m)
    {r : Bool} {x y : X} {k : Fin m}

noncomputable def swapAddress (r : Bool) (x : X) : X :=
  A.conflict.addr (!r) (H.rowEval s j r x)

def ready (x : X) := ∀ r, (A.batch c ts res).reserve r x

def targetDomain (x : X) :=
  (A.batch c ts res).reserve false x ∧
  (A.batch c ts res).reserve false (A.swapAddress false x)

theorem swap_data (h : (A.batch c ts res).reserve r x) :
    ∃ u, H.overlap s j u ∧ A.U c ts res u ∧
      A.conflict.addr r u = x ∧ A.conflict.addr (!r) u = A.swapAddress r x := by
  obtain ⟨ht,hu⟩ := h
  refine ⟨_,A.U_subset c ts res hu,hu,A.conflict.addr_of_coordinate r ht,?_⟩
  rw [swapAddress,H.rowEval_eq j r ht]

theorem swap_into (h : (A.batch c ts res).reserve r x) :
    (A.batch c ts res).reserve (!r) (A.swapAddress r x) := by
  obtain ⟨u,v,w,_,g⟩ := A.swap_data c ts res h
  rw [← g]
  refine ⟨A.conflict.inside v (!r),?_⟩
  rw [A.conflict.recover v (!r)]
  exact w

theorem swap_back (h : (A.batch c ts res).reserve r x) :
    A.swapAddress (!r) (A.swapAddress r x) = x := by
  obtain ⟨u,v,_,f,g⟩ := A.swap_data c ts res h
  rw [← g,swapAddress,H.rowEval_eq j (!r) (A.conflict.inside v (!r)),
    A.conflict.recover v (!r),Bool.not_not,f]

theorem swap_order (h : (A.batch c ts res).reserve r x) (g : (A.batch c ts res).reserve r y) :
    A.swapAddress r x ≤ A.swapAddress r y ↔ x ≤ y := by
  obtain ⟨u,hu,_,au,bu⟩ := A.swap_data c ts res h
  obtain ⟨v,hv,_,av,bv⟩ := A.swap_data c ts res g
  rw [← bu,← bv,← au,← av]
  cases r
  · exact (A.conflict.addr_same_order A.signs A.path A.pending hu hv).symm
  · exact A.conflict.addr_same_order A.signs A.path A.pending hu hv

theorem target_convex_install : ConvexI (A.targetDomain c ts res) := by
  have convex : ConvexI ((A.batch c ts res).reserve false) :=
    (Treatment.returning j A ts).reserve_convex c res false
  intro u v w h g uv vw
  have d := convex h.1 g.1 uv vw
  exact ⟨d,convex h.2 g.2 ((A.swap_order c ts res h.1 d).mpr uv)
    ((A.swap_order c ts res d g.1).mpr vw)⟩

theorem ready_into (h : A.ready c ts res x) :
    A.targetDomain c ts res (A.swapAddress true x) := by
  refine ⟨A.swap_into c ts res (h true),?_⟩
  rw [show A.swapAddress false (A.swapAddress true x) = x from A.swap_back c ts res (h true)]
  exact h false

theorem ready_back (h : A.targetDomain c ts res y) :
    A.ready c ts res (A.swapAddress false y) := by
  intro b
  cases b
  · exact h.2
  · exact A.swap_into c ts res h.1

/-- The cyclic domain and image are convex, the map is strictly
increasing, and the inverse works on the entire image. -/
theorem restricted_return :
    ConvexI (A.ready c ts res) ∧ ConvexI (A.targetDomain c ts res) ∧
    (∀ x, A.ready c ts res x → A.targetDomain c ts res (A.swapAddress true x) ∧
       A.swapAddress false (A.swapAddress true x) = x) ∧
    (∀ y, A.targetDomain c ts res y → A.ready c ts res (A.swapAddress false y) ∧
       A.swapAddress true (A.swapAddress false y) = y) ∧
    ∀ x y, A.ready c ts res x → A.ready c ts res y →
      (A.swapAddress true x < A.swapAddress true y ↔ x < y) := by
  refine ⟨(Treatment.returning j A ts).joint_convex c res,A.target_convex_install c ts res,
    fun x h => ⟨A.ready_into c ts res h,A.swap_back c ts res (h true)⟩,
    fun y h => ⟨A.ready_back c ts res h,A.swap_back c ts res h.1⟩,?_⟩
  intro u v hu hv
  rw [Std.LawfulOrderLT.lt_iff,Std.LawfulOrderLT.lt_iff,
     A.swap_order c ts res (hu true) (hv true),A.swap_order c ts res (hv true) (hu true)]

/-- Both physical slots of a reserved path agree with the same
transported address in every maximizing version. -/
theorem swap_across (hk : H.InternalAt s k) (h : (A.batch c ts res).reserve r x) :
    (L k.val).Across (H.pair.tip r x) (H.pair.tip (!r) (A.swapAddress r x)) := by
  obtain ⟨u,v,_,ax,ay⟩ := A.swap_data c ts res h
  have old : (L j.val).Across (H.pair.tip r x) (H.pair.tip (!r) (A.swapAddress r x)) := by
    rw [← ay,← ax,A.conflict.agree v r,A.conflict.agree v (!r)]
    exact ⟨_,u,legAt (s j false).2 r,((A.conflict.inside v r).2 j false).1,
      Pending.InternalAt.live v,rfl,by cases r <;> simp [legAt]⟩
  obtain ⟨w,hw,p⟩ := (Treatment.returning j A ts).max_across c res hk h
  have f := H.free w ((A.batch c ts res).closed _ _ hw).1.1 (!r)
  have g := H.free _ ((A.batch c ts res).closed _ _ (A.swap_into c ts res h)).1.1 (!r)
  rw [← p.unique old f g]
  exact p

theorem return_tip (hk : H.InternalAt s k) (h : A.ready c ts res x) :
    let S := (L k.val).rows (s k false).1
    S.tip (!(s k false).2) (H.rowEval s k false (A.swapAddress true x)) =
      H.pair.tip true x := by
  intro S
  have g := ((A.batch c ts res).closed false _ (A.ready_into c ts res h).1).1
  have e := (H.far_across s k false g).same (A.swap_across c ts res hk (h true)).symm
  rw [H.far_tip s k false g] at e
  rw [H.rowEval_eq k false g]
  exact e

end MISR.Walk.Marked.Charts

