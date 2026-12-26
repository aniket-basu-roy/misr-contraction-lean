module
public import InstallOwnership
public import SpliceEdges

/-! # No extra primitive edges are introduced during installation

At every level, the rebuilt primitive edges consist exactly of all old
primitive edges and the bridges of double jobs. The rows of cyclic lists
are included. Their separate return restrictions do not enter this count.
-/
@[expose] public section
namespace MISR.Walk.Overlay
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

def Layer.Primitive (A : Layer X P X N mate) (z v : Copy P X) :=
  ∃ a x, (A.rows a).dom x ∧ (A.rows a).Adj x z v

theorem Layer.Primitive.used {A : Layer X P X N mate} {z v : Copy P X}
    (h : A.Primitive z v) : mate z = some v := by
  obtain ⟨a,x,hx,j,hj,e⟩ := h
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (A.links a x hx j hj).1
  · exact (A.links a x hx j hj).2

namespace Plan.Round
variable (R : Round B) [Std.IsLinearOrder X] (k : Fin m) (W : Permissions J X P m N)

def BridgeEdge (z v : Copy P X) :=
  ∃ w t, two k w = true ∧ R.region k w t ∧ Unordered z v (port w false t) (port w true t)

theorem op_edges (w : B.Work) {t : X} (h : R.region k w t) (z v : Copy P X) :
    (R.op k W w).parts.strip.Adj t z v ↔
      (∃ r, (r = false ∨ two k w = true) ∧
        ((L k.val).rows (idx k w r)).Adj (coord k w r t) z v) ∨
      two k w = true ∧ Unordered z v (port w false t) (port w true t) := by
  rw [← R.tip k w false h,← R.tip k w true h]
  exact Parts.build_edges (L k.val) _ _ _ _ _ (R.chart k w) (R.region_convex k w)
    (endSlot k w) (fun r => R.links k (idx k w r)) (R.bridge k w) (R.double_path k w) t z v

theorem primitive_inherited {z v : Copy P X} (h : (L k.val).Primitive z v) :
    (R.rebuilt k W).Primitive z v := by
  obtain ⟨a,x,dx,edge⟩ := h
  obtain ⟨i,r,t,u,dt,idx',coord'⟩ := R.covers k W a x dx
  refine ⟨i,t,?_,?_⟩
  · change (R.output k W i).parts.strip.dom t
    rw [(R.output k W i).parts.dom]
    exact dt
  · change (R.output k W i).parts.strip.Adj t z v
    rw [← idx',← coord'] at edge
    unfold output at u dt edge ⊢
    cases eq : (R.addresses k).get i with
    | inl w =>
      rw [eq] at u dt edge
      exact (R.op_edges k W w dt z v).mpr (.inl ⟨r,u,edge⟩)
    | inr g =>
      rw [eq] at edge
      exact edge

theorem primitive_bridge {z v : Copy P X} (h : R.BridgeEdge k z v) :
    (R.rebuilt k W).Primitive z v := by
  obtain ⟨w,t,double,dt,edge⟩ := h
  have mem : Sum.inl w ∈ R.addresses k :=
    ((R.all_addresses k).choose_spec.2.2.1 w).mpr ⟨t,dt⟩
  obtain ⟨i,eq⟩ := List.get_of_mem mem
  refine ⟨i,t,?_⟩
  change (R.output k W i).parts.strip.dom t ∧ (R.output k W i).parts.strip.Adj t z v
  rw [(R.output k W i).parts.dom]
  unfold output
  rw [eq]
  exact ⟨dt,(R.op_edges k W w dt z v).mpr (.inr ⟨double,edge⟩)⟩

theorem primitive_edges (z v : Copy P X) :
    (R.rebuilt k W).Primitive z v ↔ (L k.val).Primitive z v ∨ R.BridgeEdge k z v := by
  refine ⟨?_,fun h => h.elim (R.primitive_inherited k W) (R.primitive_bridge k W)⟩
  rintro ⟨i,t,dt,edge⟩
  change (R.output k W i).parts.strip.dom t at dt
  change (R.output k W i).parts.strip.Adj t z v at edge
  rw [(R.output k W i).parts.dom] at dt
  unfold output at dt edge
  cases eq : (R.addresses k).get i with
  | inl w =>
    rw [eq] at dt edge
    rcases (R.op_edges k W w dt z v).mp edge with ⟨r,_,h⟩|⟨double,h⟩
    · exact .inl ⟨idx k w r,coord k w r t,(R.chart k w r).inside t dt,h⟩
    · exact .inr ⟨w,t,double,dt,h⟩
  | inr g =>
    rw [eq] at dt edge
    exact .inl ⟨g.val.idx,t,(R.untouched k g dt).1,edge⟩

theorem inherited_disjoint {z v : Copy P X} (g : R.BridgeEdge k z v) :
    ¬ (L k.val).Primitive z v := by
  obtain ⟨w,t,d,ht,e⟩ := g
  have add : R.Adds (port w false t) (port w true t) :=
    ⟨w.parent,t,false,R.double_resolved k d ht,rfl,rfl⟩
  have free : mate z = none := by
    rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact R.adds_free add
    · exact R.adds_free (R.adds_symm add)
  intro h
  rw [h.used] at free
  contradiction

/-- Exact test at any decision parameter. A bridge for another job can
never reintroduce a losing or omitted link. -/
theorem decision_edge {q : B.Key} {t : X} (h : R.D.cell q t) :
    (R.rebuilt k W).Primitive (q.1.piece.pair.tip false t) (q.1.piece.pair.tip true t) ↔
      R.Perform k q := by
  let p : B.Point := ⟨q.1,t,h.1⟩
  change (R.rebuilt k W).Primitive (p.tip false) (p.tip true) ↔ _
  rw [R.primitive_edges k W]
  constructor
  · rintro (old|⟨w,x,d,g,eq⟩)
    · have bad := old.used
      rw [p.free false] at bad
      contradiction
    have id : p.tip false = port w false x := by
      rcases eq with ⟨e,_⟩|⟨e,_⟩
      · exact e
      · have bad := (B.identify (a:=p.atom.parent) (b:=w.parent)
          p.origin.1 (R.sub k w x g) ((p.origin.2 false).1.symm.trans e)).2.1
        contradiction
    cases w with
    | inl a =>
      have same := B.identify (a:=p.atom.parent) (b:=a) p.origin.1 (R.sub k (.inl a) x g)
        ((p.origin.2 false).1.symm.trans id)
      have bad : (B.batch a).reserve false x := g.1
      rw [← same.1,← same.2.2] at bad
      exact False.elim ((p.origin.2 false).2 bad)
    | inr b =>
      let u : B.Point := ⟨b.1,x,g.1.1⟩
      have same := R.D.piece_unique (k:=q) (h:=b) (t:=t) (u:=x) (r:=false) (s:=false)
        h g.1 (id.trans (u.origin.2 false).1.symm)
      rw [same.1]
      exact g.2
  · intro yes
    exact .inr ⟨.inr q,t,rfl,⟨h,yes⟩,.inl ⟨(p.origin.2 false).1,(p.origin.2 true).1⟩⟩

/-- A pair with both ends reserved occurs as a primitive bridge exactly
in the shorter versions. Maximizing versions keep one primitive list,
whether it is cyclic or wholly omitting. -/
theorem interior_edge {a : Label J m N} {t : X} (h : Both (B:=B) a t) :
    (R.rebuilt k W).Primitive ((B.pending a.1).pair.tip false t)
      ((B.pending a.1).pair.tip true t) ↔ ¬ (B.pending a.1).InternalAt a.2 k := by
  rw [R.primitive_edges k W,← double_iff]
  have cell := ((B.batch a).closed false t (h false)).1
  constructor
  · rintro (old|⟨w,x,d,g,eq⟩)
    · have bad := old.used
      rw [(B.pending a.1).free t cell.1 false] at bad
      contradiction
    have same : a = w.parent ∧ t = x := by
      rcases eq with ⟨e,_⟩|⟨e,_⟩
      · obtain ⟨e1,_,e2⟩ := B.identify (a:=a) (b:=w.parent) cell (R.sub k w x g) e
        exact ⟨e1,e2⟩
      · have bad := (B.identify (a:=a) (b:=w.parent) cell (R.sub k w x g) e).2.1
        contradiction
    cases w with
    | inl b =>
      rw [same.1]
      exact d
    | inr b =>
      let u : B.Point := ⟨b.1,x,g.1.1⟩
      have bad := h false
      rw [same.1,same.2] at bad
      exact False.elim ((u.origin.2 false).2 bad)
  · intro d
    exact .inr ⟨.inl a,t,d,⟨h false,fun _ => h true⟩,.inl ⟨rfl,rfl⟩⟩

end Plan.Round
end MISR.Walk.Overlay
