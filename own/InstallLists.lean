module
public import InstallComplement
public import SpliceLayer
public import InstallMate

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

variable [Std.IsLinearOrder X] (k : Fin m)

/-- The cyclic word table travels with its primitive strip. The partition
and the physical matching are independent of its contents. -/
abbrev Permissions (J X P : Type) (m N : Nat) :=
  Fin m → Label J m N → Word (Copy P X) → Prop

variable (W : Permissions J X P m N)

theorem links (i : Fin N) : ((L k.val).rows i).Linked R.next := by
  intro t h j l
  have a := (L k.val).links i t h j l
  exact ⟨R.old a.1,R.old a.2⟩

theorem bridge (w : B.Work) (d : two k w = true) (t : X) (h : R.region k w t) :
    R.next (((L k.val).rows (idx k w false)).tip (endSlot k w false) (coord k w false t)) =
      some (((L k.val).rows (idx k w true)).tip (endSlot k w true) (coord k w true t)) ∧
    R.next (((L k.val).rows (idx k w true)).tip (endSlot k w true) (coord k w true t)) =
      some (((L k.val).rows (idx k w false)).tip (endSlot k w false) (coord k w false t)) := by
  rw [R.tip k w false h,R.tip k w true h]
  have e : R.Adds (port w false t) (port w true t) :=
    ⟨w.parent,t,false,R.double_resolved k d h,rfl,rfl⟩
  exact ⟨R.added e,R.added (R.adds_symm e)⟩

noncomputable def op (w : B.Work) : Assembly (L k.val) R.next where
  dom := R.region k w
  two := two k w
  idx := idx k w
  u := coord k w
  cyc := R.cyclic k w
  parts := Parts.build (L k.val) _ _ _ _ _ (R.chart k w) (R.region_convex k w)
    (endSlot k w) (fun r => R.links k (idx k w r)) (R.bridge k w) (R.double_path k w)
  inside r := (R.chart k w r).inside
  words := W k w.parent

noncomputable def uncut (z : R.Gap k) :
    Strip.Chart ((L k.val).rows z.val.idx) z.val.dom where
  toOld := id
  inside _ h := (R.untouched k z h).1
  orient := Or.inl (fun _ _ _ _ h => h)
  inj _ _ _ _ e := e
  full := by
    rintro x y a ⟨t,h,rfl⟩ ⟨v,g,rfl⟩ xy ya
    exact ⟨y,z.val.convex h g xy ya,rfl⟩

noncomputable def reuse (z : R.Gap k) : Assembly (L k.val) R.next where
  dom := z.val.dom
  two := false
  idx := fun _ => z.val.idx
  u := fun _ => id
  cyc := ((L k.val).rows z.val.idx).cyclic
  parts := Parts.build (L k.val) _ false (fun _ => z.val.idx) _ _
    (fun _ => R.uncut k z) z.val.convex id (fun _ => R.links k z.val.idx)
    (by intro h; contradiction) (by intro h; contradiction)
  inside _ := (R.uncut k z).inside
  words := (L k.val).cyclicWords z.val.idx

noncomputable def emit : R.Addr k → Assembly (L k.val) R.next
  | .inl w => R.op k W w
  | .inr z => R.reuse k z

theorem emit_unique (a b : R.Addr k) (r s : Bool) (t x : X)
    (u : r = false ∨ (R.emit k W a).two = true)
    (v : s = false ∨ (R.emit k W b).two = true)
    (h : (R.emit k W a).dom t) (g : (R.emit k W b).dom x)
    (hi : (R.emit k W a).idx r = (R.emit k W b).idx s)
    (hu : (R.emit k W a).u r t = (R.emit k W b).u s x) :
    a = b ∧ r = s ∧ t = x := by
  cases a with
  | inl w =>
    cases b with
    | inl l =>
      have f := R.unique_job k (w:=w) (b:=l) (r:=r) (s:=s) (t:=t) (x:=x) h g u v hi hu
      exact ⟨congrArg Sum.inl f.1,f.2⟩
    | inr z => exact ((R.untouched k z (x:=x) g).2 ⟨w,r,t,u,h,hi,hu⟩).elim
  | inr z =>
    cases b with
    | inl w => exact ((R.untouched k z (x:=t) h).2 ⟨w,s,x,v,g,hi.symm,hu.symm⟩).elim
    | inr y =>
      change t = x at hu
      subst x
      have eq : z.val = y.val :=
        (R.complement k).choose_spec.2.2.2.1 z.val z.property y.val y.property hi t h g
      exact ⟨congrArg Sum.inr (Subtype.ext eq),
        (u.resolve_right Bool.false_ne_true).trans (v.resolve_right Bool.false_ne_true).symm,rfl⟩

abbrev Index := Fin (R.addresses k).length
noncomputable def output (i : R.Index k) := R.emit k W ((R.addresses k).get i)

theorem exactly_once (i j : R.Index k) (r s : Bool) (t x : X)
    (u : r = false ∨ (R.output k W i).two = true)
    (v : s = false ∨ (R.output k W j).two = true)
    (h : (R.output k W i).dom t) (g : (R.output k W j).dom x)
    (hi : (R.output k W i).idx r = (R.output k W j).idx s)
    (hu : (R.output k W i).u r t = (R.output k W j).u s x) :
    i = j ∧ r = s ∧ t = x := by
  have e := R.emit_unique k W _ _ r s t x u v h g hi hu
  have nd : (R.addresses k).Nodup := (R.all_addresses k).choose_spec.1
  refine ⟨Fin.ext ?_,e.2⟩
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim ((List.pairwise_iff_getElem.mp nd _ _ i.isLt j.isLt lt) e.1)
  · exact eq
  · exact False.elim ((List.pairwise_iff_getElem.mp nd _ _ j.isLt i.isLt gt) e.1.symm)

theorem covers (a : Fin N) (x : X) (h : ((L k.val).rows a).dom x) :
    ∃ i r t, (r = false ∨ (R.output k W i).two = true) ∧
      (R.output k W i).dom t ∧ (R.output k W i).idx r = a ∧ (R.output k W i).u r t = x := by
  by_cases rem : R.Removed k a x
  · obtain ⟨w,r,t,u,d,hi,hu⟩ := rem
    have mem : Sum.inl w ∈ R.addresses k :=
      ((R.all_addresses k).choose_spec.2.2.1 w).mpr ⟨t,d⟩
    obtain ⟨i,e⟩ := List.get_of_mem mem
    refine ⟨i,r,t,?_⟩
    unfold output
    rw [e]
    exact ⟨u,d,hi,hu⟩
  · obtain ⟨z,mz,hi,hz⟩ := ((R.complement k).choose_spec.2.2.1 a x).mpr ⟨h,rem⟩
    let y : R.Gap k := ⟨z,mz⟩
    have mem : Sum.inr y ∈ R.addresses k := (R.all_addresses k).choose_spec.2.2.2 y
    obtain ⟨i,e⟩ := List.get_of_mem mem
    refine ⟨i,false,x,?_⟩
    unfold output
    rw [e]
    exact ⟨Or.inl rfl,hz,hi,rfl⟩

noncomputable def rebuilt : Layer X P X (R.addresses k).length R.next :=
  Assembly.layer (R.output k W) (R.exactly_once k W)

theorem covered (v : P × X) : (R.rebuilt k W).covered v ↔ (L k.val).covered v :=
  Assembly.covered _ _ (R.covers k W) v

end MISR.Walk.Overlay.Plan.Round

