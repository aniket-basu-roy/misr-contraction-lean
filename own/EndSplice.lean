module
public import EndSplit

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] {next : Copy P X → Option (Copy P X)}
  {U : Layer X P X 2 next} {V : X → Prop} {R : ReturnMap X}

/-- The two physical path components before joining the surviving tips.
Their tip 0 points outwards at the old end. The parameter at either
component is the original strip coordinate. -/
structure EndPair (U : Layer X P X 2 next) (V : X → Prop) (R : ReturnMap X) where
  cv : ConvexI V
  idx : Bool → Fin 2
  inj : ∀ r s, idx r = idx s → r = s
  onto : ∀ i, ∃ r, idx r = i
  dom : ∀ r, (U.rows (idx r)).dom = V
  cross : ∀ x, R.cut V x →
    next ((U.rows (idx false)).tip false x) = some ((U.rows (idx true)).tip false (R.rho x)) ∧
    next ((U.rows (idx true)).tip false (R.rho x)) = some ((U.rows (idx false)).tip false x)

namespace EndPair
open EndSplit
variable [Std.IsLinearOrder X] (H : EndPair U V R)

def chart (r : Bool) : Strip.Chart (U.rows (H.idx r)) (R.cut V) where
  toOld := R.coord r
  inside t h := (H.dom r).symm ▸ R.coord_in V h r
  orient := by
    cases r
    · exact Or.inl fun _ _ _ _ le => le
    · exact R.cut_orient V
  inj _ _ h g := R.coord_inj V h g r
  full := by
    have eq : (fun x => ∃ y, R.cut V y ∧ R.coord r y = x) = R.atEnd V r :=
      funext fun x => propext (R.atEnd_iff V r x).symm
    rw [eq]
    exact R.atEnd_convex V H.cv r

def bridge : Assembly U next where
  dom := R.cut V
  two := true
  idx := H.idx
  u := R.coord
  cyc := false
  parts := Parts.build U _ true H.idx false next H.chart (R.cut_convex H.cv) (fun _ => false)
    (fun r => U.links (H.idx r)) (fun _ => H.cross) (fun _ => rfl)
  inside r := (H.chart r).inside
  words := fun _ => False

def residualChart (r b : Bool) :
    Strip.Chart (U.rows (H.idx r)) (gap V (R.atEnd V r) b) where
  toOld := id
  inside _ h := by rw [H.dom]; exact h.1
  orient := .inl (fun _ _ _ _ le => le)
  inj _ _ _ _ e := e
  full := by
    rintro x y z ⟨u,h,rfl⟩ ⟨v,g,rfl⟩ xy yz
    exact ⟨y,gap_convex H.cv (R.atEnd_convex V H.cv r) b h g xy yz,rfl⟩

def residual (r b : Bool) : Assembly U next where
  dom := gap V (R.atEnd V r) b
  two := false
  idx := fun _ => H.idx r
  u := fun _ => id
  cyc := false
  parts := Parts.build U _ false (fun _ => H.idx r) false next (fun _ => H.residualChart r b)
    (gap_convex H.cv (R.atEnd_convex V H.cv r) b) (fun _ => false)
    (fun _ => U.links (H.idx r)) (by intro h; contradiction) (by intro h; contradiction)
  inside _ := (H.residualChart r b).inside
  words := fun _ => False

def emit : Code → Assembly U next
  | none => H.bridge
  | some (r,b) => H.residual r b

def output (i : Fin 5) : Assembly U next := H.emit (address i)

theorem unique (i j : Code) (r s : Bool) (x y : X)
    (u : r = false ∨ (H.emit i).two = true) (v : s = false ∨ (H.emit j).two = true)
    (h : (H.emit i).dom x) (g : (H.emit j).dom y)
    (ind : (H.emit i).idx r = (H.emit j).idx s)
    (param : (H.emit i).u r x = (H.emit j).u s y) :
    i = j ∧ r = s ∧ x = y := by
  rcases i with _|⟨a,b⟩ <;> rcases j with _|⟨c,d⟩
  · have eq := H.inj r s ind
    subst s
    exact ⟨rfl,rfl,R.coord_inj V h g r param⟩
  · have eq := H.inj r c ind
    subst c
    change R.coord r x = y at param
    subst y
    exact False.elim (g.2.1 (R.coord_mem V h r))
  · have eq := H.inj a s ind
    subst s
    change x = R.coord a y at param
    subst x
    exact False.elim (h.2.1 (R.coord_mem V g a))
  · have eq := H.inj a c ind
    subst c
    change x = y at param
    subst y
    have bd : b = d := gap_unique h g
    subst d
    exact ⟨rfl,(u.resolve_right Bool.false_ne_true).trans
      (v.resolve_right Bool.false_ne_true).symm,rfl⟩

theorem once (i j : Fin 5) (r s : Bool) (x y : X)
    (u : r = false ∨ (H.output i).two = true) (v : s = false ∨ (H.output j).two = true)
    (h : (H.output i).dom x) (g : (H.output j).dom y)
    (ind : (H.output i).idx r = (H.output j).idx s)
    (param : (H.output i).u r x = (H.output j).u s y) : i = j ∧ r = s ∧ x = y := by
  have eq := H.unique (address i) (address j) r s x y u v h g ind param
  exact ⟨address_inj eq.1,eq.2⟩

theorem complete (i : Fin 2) (x : X) (live : (U.rows i).dom x) :
    ∃ j r t, (r = false ∨ (H.output j).two = true) ∧ (H.output j).dom t ∧
      (H.output j).idx r = i ∧ (H.output j).u r t = x := by
  obtain ⟨r,rfl⟩ := H.onto i
  rw [H.dom] at live
  by_cases matchEnd : R.atEnd V r x
  · obtain ⟨t,h,rfl⟩ := (R.atEnd_iff V r x).mp matchEnd
    exact ⟨0,r,t,.inr rfl,h,rfl,rfl⟩
  · obtain ⟨b,h⟩ := EndSplit.gap_cover live matchEnd
    refine ⟨number (some (r,b)),false,x,.inl rfl,?_⟩
    unfold output
    rw [address_number]
    exact ⟨h,rfl,rfl⟩

def layer : Layer X P X 5 next := Assembly.layer H.output H.once

end EndPair

end MISR.Walk.Overlay.Cyclic

