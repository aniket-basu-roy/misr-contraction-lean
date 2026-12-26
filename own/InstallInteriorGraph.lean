module
public import InstallInteriorReturn
public import InstallLists

/-! # Reading the partial return on the single installed list

A version stores the return only on a cyclic strip. The common mate
still names the same matching pair in the version omitting all returns.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] [Std.IsLinearOrder X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) {a : Label J m N} {x y : X} {z : Copy P X}

theorem reserved_next (h : (B.batch a).reserve false x) :
    R.next ((B.pending a.1).pair.tip false x) = some z ↔
      Both (B:=B) a x ∧ (B.pending a.1).pair.tip true x = z := by
  have hx := ((B.batch a).closed false x h).1
  constructor
  · intro g
    rcases R.next_iff.mp g with old|⟨b,t,q,f,e,d⟩
    · rw [(B.pending a.1).free x hx.1 false] at old
      contradiction
    obtain ⟨rfl,rfl,rfl⟩ := B.identify (a:=b) (b:=a) (R.resolved_cell f) hx e
    refine ⟨?_,d⟩
    rcases f with both|⟨w,eq,hw,_⟩
    · exact both
    · subst b
      exact False.elim (((Point.origin (B:=B) ⟨w.1,t,hw.1⟩).2 false).2 h)
  · rintro ⟨g,rfl⟩
    exact R.added ⟨a,x,false,.inl g,rfl,rfl⟩

variable (k : Fin m)

/-- The exact chart used by a one-input interior job. -/
noncomputable def primitive (a : Label J m N) : Strip X P X :=
  (R.chart k (.inl a) false).single (R.region_convex k (.inl a)) (R.cyclic k (.inl a))

theorem primitive_dom (hk : (B.pending a.1).InternalAt a.2 k) (x : X) :
    (R.primitive k a).dom x ↔ (B.batch a).reserve false x := by
  change R.region k (.inl a) x ↔ _
  exact ⟨And.left,fun h => ⟨h,fun bad => (((double_iff k a).mp bad) hk).elim⟩⟩

theorem primitive_cyclic (hk : (B.pending a.1).InternalAt a.2 k) :
    (R.primitive k a).cyclic = true ↔ R.omitIndex a ≠ k := by
  have neg : ¬ two (B:=B) k (.inl a) = true := fun g => ((double_iff k a).mp g) hk
  change R.cyclic k (.inl a) = true ↔ _
  simp [cyclic,show two (B:=B) k (.inl a) = false from Bool.eq_false_iff.mpr neg]

open Marked Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
    {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : Complete X) (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)

/-- One non-omitting maximizing version stores exactly the original
partial matching restricted to joint reservations. No restriction to
actual parameters or to an individual phase block is made. -/
theorem primitive_graph (hA : B.batch a = A.batch c ts res)
    (hk : (B.pending a.1).InternalAt a.2 k)
    (hx : (R.primitive k a).dom x) (hy : (R.primitive k a).dom y) :
    let T := R.primitive k a
    let b := (a.2 k false).2
    (T.cyclic = true ∧ R.next (T.tip b x) = some (T.tip (!b) y)) ↔
      R.omitIndex a ≠ k ∧ A.ready c ts res x ∧ A.swapAddress true x = y := by
  intro T b
  have src : T.tip b x = (B.pending a.1).pair.tip false x := R.tip k (.inl a) false hx
  have main := R.reserved_next (a:=a) (z:=T.tip (!b) y) ((R.primitive_dom k hk x).mp hx)
  have both : Both (B:=B) a x ↔ A.ready c ts res x := by rw [Both,hA]; rfl
  rw [src,main,both,R.primitive_cyclic k hk]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  have goal : T.tip (!b) (A.swapAddress true x) = (B.pending a.1).pair.tip true x :=
    A.return_tip c ts res hk h
  have live : T.dom (A.swapAddress true x) := by
    apply (R.primitive_dom k hk _).mpr
    rw [hA]
    exact (A.ready_into c ts res h).1
  rw [← goal]
  exact ⟨fun e => T.inject _ (T.last_le (!b)) _ _ live hy
    (congrArg (fun z : Copy P X => z.1.2) e),congrArg (T.tip (!b))⟩

end MISR.Walk.Overlay.Plan.Round

namespace MISR.Walk.Overlay.Parts
variable {X P : Type} [LE X] [Std.IsLinearOrder X] {N : Nat}
    {mate : Copy P X → Option (Copy P X)}

/-- Identify the strip produced by the single-input branch of the
actual constructor, retaining its cyclic flag. -/
theorem build_single (L : Layer X P X N mate) (D : X → Prop) (two : Bool) (idx : Bool → Fin N)
    (cyc : Bool) (M : Copy P X → Option (Copy P X))
    (chart : ∀ r, Strip.Chart (L.rows (idx r)) D) (conv : ConvexI D) (s : Bool → Bool)
    (links : ∀ r, (L.rows (idx r)).Linked M)
    (cross : two = true → ∀ t, D t →
      M ((L.rows (idx false)).tip (s false) ((chart false).toOld t)) =
        some ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) ∧
      M ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) =
        some ((L.rows (idx false)).tip (s false) ((chart false).toOld t)))
    (path : two = true → cyc = false) (single : two ≠ true) :
    (build L D two idx cyc M chart conv s links cross path).strip =
      (chart false).single conv cyc := by
  cases two
  · rfl
  · contradiction

end MISR.Walk.Overlay.Parts

namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind
variable {X P J : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    (F : Family J X m L) (c : Complete X) (res : Fin m)
    (full : ∀ i, (F.pending i).FullLegs)
    (D : DecisionData (F.plan c res)) (π : List (F.plan c res).Atom)
    {a : Label J m N} {j : Fin m} (A : Charts (F.pending a.1) a.2 j)
    (ts : List {t // (F.pending a.1).cell a.2 t})

theorem installed_return (h : F.treatment a = .returning j A ts) {k : Fin m}
    (hk : (F.pending a.1).InternalAt a.2 k) :
    let R := F.round c res full D π
    let T := R.primitive k a
    let b := (a.2 k false).2
    (∀ x, T.dom x ↔ (A.batch c ts res).reserve false x) ∧
    (∀ x, A.ready c ts res x → T.dom x ∧ T.dom (A.swapAddress true x)) ∧
    ∀ x y, T.dom x → T.dom y →
      ((T.cyclic = true ∧ R.next (T.tip b x) = some (T.tip (!b) y)) ↔
        R.omitIndex a ≠ k ∧ A.ready c ts res x ∧ A.swapAddress true x = y) := by
  intro R T b
  have eq : (F.plan c res).batch a = A.batch c ts res := by
    change (F.treatment a).localBatch c res = _
    rw [h]
    rfl
  have dom (x : X) : T.dom x ↔ (A.batch c ts res).reserve false x := by
    rw [← eq]
    exact R.primitive_dom k hk x
  exact ⟨dom,fun x g => ⟨(dom x).mpr (g false),(dom _).mpr (A.ready_into c ts res g).1⟩,
    fun _ _ hx hy => R.primitive_graph k (a:=a) A c ts res eq hk hx hy⟩

end MISR.Walk.Marked.Family

namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] [Std.IsLinearOrder X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) (k : Fin m) (W : Permissions J X P m N) {a : Label J m N}

theorem primitive_output (hk : (B.pending a.1).InternalAt a.2 k)
    (live : ∃ x, (B.batch a).reserve false x) :
    ∃ i, (R.rebuilt k W).rows i = R.primitive k a ∧
      (R.rebuilt k W).cyclicWords i = W k a := by
  obtain ⟨x,hx⟩ := live
  have mem : Sum.inl (.inl a) ∈ R.addresses k :=
    ((R.all_addresses k).choose_spec.2.2.1 (.inl a)).mpr ⟨x,(R.primitive_dom k hk x).mpr hx⟩
  obtain ⟨i,hi⟩ := List.get_of_mem mem
  refine ⟨i,?_⟩
  change (R.output k W i).parts.strip = R.primitive k a ∧ (R.output k W i).words = W k a
  unfold output
  rw [hi]
  refine ⟨?_,rfl⟩
  exact Parts.build_single (L k.val) _ _ _ _ _ (R.chart k (.inl a))
    (R.region_convex k (.inl a)) (endSlot k (.inl a)) (fun r => R.links k _)
    (R.bridge k (.inl a)) (R.double_path k (.inl a)) (fun h => ((double_iff k a).mp h) hk)

end MISR.Walk.Overlay.Plan.Round

namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind
variable {X P J : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    (F : Family J X m L) (c : Complete X) (res : Fin m)
    (full : ∀ i, (F.pending i).FullLegs)
    (D : DecisionData (F.plan c res)) (π : List (F.plan c res).Atom)
    {a : Label J m N} {j : Fin m} (A : Charts (F.pending a.1) a.2 j)
    (ts : List {t // (F.pending a.1).cell a.2 t})

/-- One actual row list of the rebuilt layer realizes the complete
return graph of the nonempty reservation. The equality holds for any
cyclic permissions, including any later choice of phase cuts. -/
theorem rebuilt_return (h : F.treatment a = .returning j A ts) {k : Fin m}
    (hk : (F.pending a.1).InternalAt a.2 k)
    (live : ∃ x, (A.batch c ts res).reserve false x)
    (W : Plan.Round.Permissions J X P m N) :
    let R := F.round c res full D π
    let b := (a.2 k false).2
    ∃ i, (R.rebuilt k W).cyclicWords i = W k a ∧
      let T := (R.rebuilt k W).rows i
      (∀ x, T.dom x ↔ (A.batch c ts res).reserve false x) ∧
      (∀ x, A.ready c ts res x → T.dom x ∧ T.dom (A.swapAddress true x)) ∧
      ∀ x y, T.dom x → T.dom y →
        ((T.cyclic = true ∧ R.next (T.tip b x) = some (T.tip (!b) y)) ↔
          R.omitIndex a ≠ k ∧ A.ready c ts res x ∧ A.swapAddress true x = y) := by
  intro R b
  have eq : (F.plan c res).batch a = A.batch c ts res := by
    change (F.treatment a).localBatch c res = _
    rw [h]
    rfl
  rw [← eq] at live
  obtain ⟨i,f,g⟩ := R.primitive_output k W (a:=a) hk live
  refine ⟨i,g,?_⟩
  rw [f]
  exact F.installed_return c res full D π A ts h hk

end MISR.Walk.Marked.Family

