module
public import DecisionTable

/-! # A point contact on genuinely reversed old paths

The two identical versions each have two length-one paths per parameter.
The old links carry x to -x. Atom false uses the initial ports over
[-1,1], and atom true uses the opposite ports at the singleton 0.
Both legs encounter the same competing atom, and only at parameter zero.
-/
@[expose] public section
namespace MISR.Walk.Overlay.ReversedPath
open Plan

abbrev Panel := Fin 2 × Bool

def mate (z : Copy Panel Int) : Option (Copy Panel Int) :=
  if z.1.1.2 = z.2 then none else some (((z.1.1.1,!z.1.1.2),-z.1.2),!z.2)

def unit (x : Int) := -1 ≤ x ∧ x ≤ 1

def row (k : Fin 2) : Strip Int Panel Int where
  dom := unit
  convex := by intro x y z a b; unfold unit at *; omega
  d := 1
  panel i := (k,decide (i ≠ 0))
  level i x := if i = 0 then x else -x
  port _ := false
  oriented i _ := by
    by_cases h : i = 0
    · exact Or.inl (by intro x y _ _ e; simp [h,e])
    · exact Or.inr (by intro x y _ _ e; simp [h,e])
  inject := by
    intro i _ x y _ _ e
    by_cases h : i = 0 <;> simp [h] at e <;> exact e
  image := by
    rintro i _ a b c ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ uv vw
    unfold unit at *
    by_cases h : i = 0
    · simp only [h,ite_true] at *
      exact ⟨b,by omega,rfl⟩
    · simp only [h,ite_false] at *
      exact ⟨-b,by omega,by omega⟩
  cyclic := false

def layers (_ : Nat) : Layer Int Panel Int 2 mate where
  rows := row
  separate := by
    intro s i t j _ _ hi hj _ _ ne eq
    have e : (s,decide (i ≠ 0)) = (t,decide (j ≠ 0)) := congrArg Prod.fst eq
    simp at e
    change i ≤ 1 at hi
    change j ≤ 1 at hj
    exact ne.elim (fun h => h e.1) (fun h => h (by omega))
  links := by
    intro s u _ i hi
    change i < 1 at hi
    have e : i = 0 := by omega
    subst i
    simp [mate,flip,Strip.entry,row]
  cyclicWords _ _ := False

def slot (r : Bool) : Fin 2 := if r then 1 else 0

def intervalOf (i : Bool) (x : Int) := if i then x = 0 else unit x

theorem small {i : Bool} {x : Int} (h : intervalOf i x) : unit x := by
  cases i
  · exact h
  · change x = 0 at h
    subst x
    unfold unit; decide

def pair (i : Bool) : PairMap Int Panel Int where
  dom := intervalOf i
  convex := by
    intro x y z a b h k
    cases i <;> simp only [intervalOf,unit,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  panel r := (slot r,i)
  level _ x := x
  port _ := i
  order _ := Or.inl (fun _ _ _ _ e => e)
  inject _ _ _ _ _ e := e

def pending (i : Bool) : Pending Int 2 layers where
  pair := pair i
  free := by intro x _ r; simp [mate,PairMap.tip,pair]
  covered := by
    intro x hx r j _
    cases i
    · exact ⟨slot r,0,x,show 0 ≤ 1 by decide,hx,rfl⟩
    · change x = 0 at hx
      subst x
      exact ⟨slot r,1,0,Nat.le_refl 1,show unit 0 by unfold unit; decide,by simp [layers,row,Strip.entry,pair,PairMap.tip]⟩
  path := by intro _ _ _ _ _ _ _ _ _; rfl

def key (i : Bool) : Signature 2 2 := fun _ r => (slot r,i)

theorem cell {i : Bool} {x : Int} (hx : intervalOf i x) : (pending i).cell (key i) x := by
  refine ⟨hx,fun j r => ⟨rfl,x,small hx,?_⟩⟩
  cases i
  · rfl
  · change x = 0 at hx
    subst x
    simp [Strip.tip,Strip.side,Strip.lastRow,PairMap.tip,key,pending,pair,layers,row]

theorem clear (i : Bool) (s : Signature 2 2) : ¬ (pending i).Internal s := by
  intro h
  obtain ⟨j,l,_,_,_,hx,_⟩ := ((pending i).internal_iff s).mp h
  have same := (pending i).cell_unique hx (cell (i:=i) hx.1)
  subst s
  exact (by decide : slot false ≠ slot true) l

def plan : Plan Bool Int 2 layers where
  pending := pending
  matching := by
    intro i j r s x y _ _ e
    have a : slot r = slot s := congrArg (fun v => v.1.1.1) e
    exact ⟨congrArg Prod.snd e,(by decide : ∀ r s, slot r = slot s → r = s) r s a⟩
  batch a := Batch.plain (clear a.1 a.2)

def atom (i : Bool) : plan.Atom where
  parent := (i,key i)
  active := ((pending i).mem_atoms _).mpr ⟨0,cell (i:=i) (by cases i <;> simp [intervalOf,unit])⟩
  piece := (pending i).clip ((pending i).cell (key i)) ((pending i).cell_convex (key i))
    (fun _ h => h)
  mem := List.mem_cons_self

def side (i r : Bool) : plan.Leg := (atom i,r)

theorem dom (i : Bool) (x : Int) : (atom i).dom x ↔ intervalOf i x :=
  ⟨fun h => (show (pending i).cell (key i) x from h).1,cell⟩

theorem dst (r : Bool) {x : Int} (hx : unit x) :
    (side false r).dst (by decide) x = -x := by
  let e := side false r
  have d : e.1.dom x := (dom false x).mpr hx
  have a := e.across (by decide) d
  have b : (layers (e.winner (by decide)).val).Across (e.1.piece.pair.tip e.2 x)
      (((slot r,true), -x),true) :=
    ⟨slot r,x,false,rfl,hx,rfl,rfl⟩
  exact congrArg (fun u => u.1.2) (a.same b)

theorem reversed (r : Bool) {x : Int} (hx : unit x) : (side false r).F (by decide) x = -x :=
  ((side false r).eval (by decide) ((dom false x).mpr hx)).trans (dst r hx)

theorem visit (r : Bool) {x : Int} (hx : unit x) :
    Leg.Visit (by decide) (side false r) (side true r) x ↔ x = 0 := by
  have d := dst r hx
  unfold Leg.Visit
  rw [d]
  constructor
  · rintro ⟨_,_,t,ht,h⟩
    have et : t = 0 := (dom true _).mp ht
    change t = -x at h
    omega
  · intro eq
    refine ⟨(dom false x).mpr hx,rfl,0,(dom true 0).mpr rfl,?_⟩
    change 0 = -x
    omega

theorem full : plan.Full := by
  rintro ⟨⟨i,s⟩,_,G,hG⟩
  have ee : G = (pending i).clip ((pending i).cell s) ((pending i).cell_convex s) (fun _ h => h) := List.mem_singleton.mp hG
  subst G
  apply (pending i).clip_full (s:=s) _ _ (fun _ h => h)
  intro r
  rintro x y z ⟨u,d,rfl⟩ ⟨v,g,rfl⟩ xy yz
  exact ⟨y,(pair i).convex d g xy yz,rfl⟩

noncomputable def data : plan.DecisionData := by
  let h := plan.population [false,true] (by intro i; cases i <;> simp)
  exact ⟨by decide,full,h.choose,h.choose_spec.1,h.choose_spec.2⟩


/-- A strictly decreasing actual transfer, including both endpoints. -/
theorem decreasing (r : Bool) {x y : Int} (hx : unit x) (hy : unit y) (lt : x < y) :
    (side false r).F (by decide) y < (side false r).F (by decide) x := by
  rw [reversed r hx, reversed r hy]
  omega

/-- Two side intervals must stay separate even though their visits agree. -/
theorem three (D : plan.DecisionData) :
    D.rank (atom false) (-1) < D.rank (atom false) 0 ∧
    D.rank (atom false) 0 < D.rank (atom false) 1 := by
  have split {x : Int} (hx : unit x) (ne : x ≠ 0) :
      D.rank (atom false) x ≠ D.rank (atom false) 0 := by
    intro same
    have h0 : unit 0 := by unfold unit; decide
    have c := D.constant (k:=(atom false,D.rank (atom false) 0)) (x:=0) (y:=x)
      ⟨(dom false 0).mpr h0,rfl⟩ ⟨(dom false x).mpr hx,same⟩ false (side true false)
    exact ne ((visit false hx).mp (c.mp ((visit false h0).mpr rfl)))
  exact ⟨Nat.lt_of_le_of_ne (D.mono _ _ _ (by decide))
      (split (by unfold unit; decide) (by decide)),
    Nat.lt_of_le_of_ne (D.mono _ _ _ (by decide))
      (Ne.symm (split (by unfold unit; decide) (by decide)))⟩

end MISR.Walk.Overlay.ReversedPath

