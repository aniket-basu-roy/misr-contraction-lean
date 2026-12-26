module
public import Plan

/-! # The simultaneous interior update on the physical paths

The policy may omit different joins in different versions. Both legs must
be reserved at the SAME original parameter. Reach allows all finite chains
of primitives, old cyclic steps and added links. For old cyclic vertices
we deliberately allow a superset of all possible steps. They are
inaccessible from both the affected paths and the survivors.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

abbrev Policy (J X : Type) (m N : Nat) := Fin m → Label J m N → X → Prop

def Only (W : Policy J X m N) (a : Label J m N) : Policy J X m N :=
  fun i b t => a = b ∧ W i b t

def Link (B : Plan J X m L) (W : Policy J X m N) (k : Fin m)
    (a : Label J m N) (z w : Copy P X) : Prop :=
  ∃ (r : Bool) (t : X), W k a t ∧ (∀ q, (B.batch a).reserve q t) ∧
    (B.pending a.1).pair.tip r t = z ∧ (B.pending a.1).pair.tip (!r) t = w

variable {a b : Label J m N} {W V : Policy J X m N} {k : Fin m}
  {z w u : Copy P X} {p : B.Point} {r : Bool}

theorem Link.symm (e : B.Link W k a z w) : B.Link W k a w z := by
  obtain ⟨q,t,h,g,rfl,rfl⟩ := e
  exact ⟨!q,t,h,g,rfl,by rw [Bool.not_not]⟩

theorem Link.left (e : B.Link W k a z w) : B.Reserved a z := by
  obtain ⟨q,t,_,g,rfl,_⟩ := e
  exact ⟨q,t,g q,rfl⟩

theorem Link.right (e : B.Link W k a z w) : B.Reserved a w := e.symm.left

/-- The same physical matching is used for all additions, even when
a mask accepts different subsets of its pairs. -/
theorem Link.unique {j : Fin m} (e : B.Link W k a z w) (f : B.Link V j b z u) :
    a = b ∧ w = u := by
  obtain ⟨q,t,_,g,rfl,rfl⟩ := e
  obtain ⟨s,x,_,h,eq,rfl⟩ := f
  obtain ⟨ha,hq,ht⟩ := B.identify (a:=a) (b:=b) ((B.batch a).closed _ _ (g q)).1
    ((B.batch b).closed _ _ (h s)).1 eq.symm
  subst b s x
  exact ⟨rfl,rfl⟩

theorem Link.ne (e : B.Link W k a z w) : z ≠ w := by
  obtain ⟨q,t,_,g,rfl,rfl⟩ := e
  intro eq
  have h := B.identify (a:=a) (b:=a) ((B.batch a).closed _ _ (g q)).1
    ((B.batch a).closed _ _ (g (!q))).1 eq
  have bad := h.2.1
  cases q <;> contradiction

def Cyclic (D : Layer X P X N mate) (z : Copy P X) :=
  ∃ i n t, D.rowAt i n t z.1 ∧ (D.rows i).cyclic = true

theorem old_path {D : Layer X P X N mate} {l : Slot N}
    (endp : D.terminalAt l z) (on : D.Together z w) : ¬ Cyclic D w := by
  obtain ⟨k,i,j,t,h,g⟩ := on
  obtain ⟨path,v,hv,rfl⟩ := endp
  rintro ⟨d,n,x,a,cyc⟩
  have eq := (D.row_unique (D.terminal_row (s:=l.1) (r:=l.2) hv) h).1.trans
    (D.row_unique g a).1
  rw [← eq,path] at cyc
  contradiction

inductive Reach (B : Plan J X m L) (W : Policy J X m N) (k : Fin m) :
    Copy P X → Copy P X → Prop where
  | stay (x) : Reach B W k x x
  | old {x y} : (L k.val).Together x y → Reach B W k x y
  | cycle {x y} : Cyclic (L k.val) x → Cyclic (L k.val) y → Reach B W k x y
  | add {i x y} : B.Link W k i x y → Reach B W k x y
  | trans {x y v} : Reach B W k x y → Reach B W k y v → Reach B W k x v

theorem Reach.symm (h : B.Reach W k z w) : B.Reach W k w z := by
  induction h with
  | stay => exact .stay _
  | old e => exact .old e.symm
  | cycle h g => exact .cycle g h
  | add e => exact .add e.symm
  | trans _ _ f g => exact .trans g f

/-- The support of one interior in a given version includes every vertex
of every old path touched by a reserved terminal. -/
def Support (B : Plan J X m L) (k : Fin m) (a : Label J m N) (z : Copy P X) :=
  ∃ x, B.Reserved a x ∧ (L k.val).Together x z

theorem Reserved.support (h : B.Reserved a z) (k : Fin m) : B.Support k a z := by
  obtain ⟨_,t⟩ := h.incident k
  exact ⟨z,h,t.together⟩

theorem Support.owner (h : B.Support k a z) (g : B.Reserved b z) : a = b := by
  obtain ⟨_,f,t⟩ := h
  obtain ⟨_,endp⟩ := g.incident k
  exact (f.saturate g.free endp t).unique g

theorem Support.unique (h : B.Support k a z) (g : B.Support k b z) : a = b := by
  obtain ⟨_,f,t⟩ := h
  obtain ⟨_,d,e⟩ := g
  exact Support.owner (a:=a) (k:=k) ⟨_,f,t.trans e.symm⟩ d

theorem Support.open_path (h : B.Support k a z) : ¬ Cyclic (L k.val) z := by
  obtain ⟨_,f,t⟩ := h
  obtain ⟨_,d⟩ := f.incident k
  exact old_path d t

/-- Project any finite chain within an interior to the update for that
owner in isolation. This proves closure under arbitrarily many returns. -/
theorem Reach.localize (h : B.Reach W k z w) (d : B.Support k a z) :
    B.Support k a w ∧ B.Reach (Only W a) k z w := by
  induction h with
  | stay => exact ⟨d,.stay _⟩
  | old e =>
    obtain ⟨_,f,t⟩ := d
    exact ⟨⟨_,f,t.trans e⟩,.old e⟩
  | cycle c _ => exact (d.open_path c).elim
  | add e =>
    have same := d.owner e.left
    have right := e.right.support k
    rw [← same] at right
    obtain ⟨q,t,h,g,ex,ey⟩ := e
    exact ⟨right,.add ⟨q,t,⟨same,h⟩,g,ex,ey⟩⟩
  | trans _ _ f g =>
    obtain ⟨dx,hx⟩ := f d
    obtain ⟨dy,hy⟩ := g dx
    exact ⟨dy,hx.trans hy⟩

theorem Reach.include_only (h : B.Reach (Only W a) k z w) : B.Reach W k z w := by
  induction h with
  | stay => exact .stay _
  | old e => exact .old e
  | cycle c f => exact .cycle c f
  | add e =>
    obtain ⟨q,t,h,g,ex,ey⟩ := e
    exact .add ⟨q,t,h.2,g,ex,ey⟩
  | trans _ _ f g => exact f.trans g

theorem Support.isolated (h : B.Support k a z) :
    B.Reach W k z w ↔ B.Reach (Only W a) k z w :=
  ⟨fun e => (e.localize h).2,Reach.include_only⟩

theorem Support.noninterference (h : B.Support k a z) (g : B.Support k b w)
    (e : B.Reach W k z w) : a = b := (e.localize h).1.unique g

theorem Point.unaffected (p : B.Point) (r : Bool) (k : Fin m) (a : Label J m N) :
    ¬ B.Support k a (p.tip r) := by
  rintro ⟨_,f,t⟩
  exact p.outside r a (f.saturate (p.free r) (p.incident k r) t)

/-- No chain starting anywhere on a survivor's old path can use an
interior link or enter a cyclic strip. -/
theorem Reach.preserve (h : B.Reach W k z w)
    (d : (L k.val).Together (p.tip r) z) : (L k.val).Together (p.tip r) w := by
  induction h with
  | stay => exact d
  | old e => exact d.trans e
  | cycle c _ => exact (old_path (p.incident k r) d c).elim
  | add e => exact (p.unaffected r k _ ⟨_,e.left,d.symm⟩).elim
  | trans _ _ f g => exact g (f d)

theorem Point.unchanged (p : B.Point) (r : Bool) (k : Fin m) (W : Policy J X m N)
    (w : Copy P X) :
    B.Reach W k (p.tip r) w ↔ (L k.val).Together (p.tip r) w :=
  ⟨fun h => h.preserve (p.incident k r).together,Reach.old⟩

theorem Point.untouched (p : B.Point) (r : Bool) (h : B.Reach W k (p.tip r) w) :
    ¬ Cyclic (L k.val) w ∧ ∀ b u, ¬ B.Link W k b w u := by
  have t := (p.unchanged r k W w).mp h
  exact ⟨old_path (p.incident k r) t,fun b _ e => p.unaffected r k b ⟨_,e.left,t.symm⟩⟩

end MISR.Walk.Overlay.Plan
