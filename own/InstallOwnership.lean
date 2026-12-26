module
public import InstallLists

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

variable [Std.IsLinearOrder X] (k : Fin m) (W : Permissions J X P m N)

/-- Every nonempty interval in the construction has an actual output
row list, and every output row list is nonempty. -/
theorem live (i : R.Index k) : ∃ t, ((R.rebuilt k W).rows i).dom t := by
  have mem := (R.addresses k).get_mem i
  change ∃ t, (R.output k W i).parts.strip.dom t
  rw [(R.output k W i).parts.dom]
  unfold output
  cases e : (R.addresses k).get i with
  | inl w =>
    rw [e] at mem
    exact ((R.all_addresses k).choose_spec.2.2.1 w).mp mem
  | inr z => exact z.val.live

theorem noCyclic {a : Fin N} (h : ((L k.val).rows a).cyclic = true) (x : X) :
    ¬ R.Removed k a x := by
  rintro ⟨w,r,t,_,d,rfl,_⟩
  have eq : ((L k.val).rows (idx k w r)).cyclic = false := (R.own k d r).1
  rw [eq] at h
  contradiction

theorem intact {a : Fin N} (h : ∀ x, ¬ R.Removed k a x)
    (liveOld : ∃ t, ((L k.val).rows a).dom t) :
    ∃ i, (R.rebuilt k W).rows i = (L k.val).rows a ∧
      (R.rebuilt k W).cyclicWords i = (L k.val).cyclicWords a := by
  obtain ⟨t,ht⟩ := liveOld
  obtain ⟨z,hz,rfl,_⟩ := ((R.complement k).choose_spec.2.2.1 a t).mpr ⟨ht,h t⟩
  let y : R.Gap k := ⟨z,hz⟩
  have mem : Sum.inr y ∈ R.addresses k := (R.all_addresses k).choose_spec.2.2.2 y
  obtain ⟨i,hi⟩ := List.get_of_mem mem
  have eq := (R.complement k).choose_spec.2.2.2.2 z hz h
  refine ⟨i,?_⟩
  change (R.output k W i).parts.strip = _ ∧ (R.output k W i).words = _
  unfold output
  rw [hi]
  refine ⟨?_,rfl⟩
  have single (S : Strip X P X) (D : X → Prop) (cv : ConvexI D)
      (f : S.Chart D) (e : D = S.dom) (g : f.toOld = id) :
      f.single cv S.cyclic = S := by
    subst D
    cases S
    cases f
    cases g
    rfl
  exact single _ _ z.convex (R.uncut k y) eq rfl

/-- A residual terminal can occur on an extended path, but cannot be
absorbed into a new cycle or into a previously cyclic row list. -/
theorem safe (p : B.Point) (r : Bool) : (R.rebuilt k W).pathOnly (p.tip r).1 := by
  intro i d t h
  obtain ⟨s,j,u,g,e⟩ := Assembly.preimage (R.output k W) (R.exactly_once k W) h
  change (R.output k W i).parts.strip.cyclic = false
  rw [(R.output k W i).parts.flag]
  unfold output at u g e ⊢
  cases eq : (R.addresses k).get i with
  | inl w =>
    rw [eq] at u g e
    cases w with
    | inl a =>
      let w : B.Work := .inl a
      have ar := R.reserve_port k (a:=a) (r:=s) (t:=t) g u
      have hu : ((L k.val).rows (idx k w s)).dom (coord k w s t) :=
        (R.chart k w s).inside t g
      have top := (L k.val).terminal_row (s:=idx k w s) (r:=endSlot k w s) hu
      rw [R.tip k w s g] at top
      exact (p.unaffected r k a ⟨_,ar,_,_,j,_,top,e⟩).elim
    | inr q => rfl
  | inr z =>
    rw [eq] at e
    exact p.atom.piece.path p.t p.live r k.val k.isLt _ _ _ e

end MISR.Walk.Overlay.Plan.Round

