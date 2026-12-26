module
public import RangeInterval
public import Conflict

/-!
# An internal conflict with a gap in both parameter ranges

In the integer order both legs send x in [0,1] to level 2x on distinct
panels. The old row chart is u ↦ -u. These data satisfy Pending but not
the interval-image requirement of a full link bijection.
-/
@[expose] public section
namespace MISR.Walk.Overlay.GapExample
open Example

def doubling : PairMap Int Bool Int where
  dom := interval 0 1 true true
  convex := interval_convex ..
  panel := id
  port := id
  level _ x := 2*x
  order _ := Or.inl (by intro x y _ _ le; change 2*x ≤ 2*y; omega)
  inject := by intro r x y _ _ eq; change 2*x = 2*y at eq; omega

theorem ends (j : Fin 6) (r : Bool) (x : Int) :
    (layers j.val).terminalAt (key j r) (doubling.tip r x) := by
  have eq : doubling.tip r x = arc.tip r (if r then -2*x-1 else -2*x) := by
    cases r <;> simp [doubling,arc,PairMap.tip] <;> omega
  rw [eq]
  exact end_at j r _

def H : Pending Int 6 layers where
  pair := doubling
  free := by intro x _ r; cases r <;> rfl
  covered := by
    intro x _ r j hj
    obtain ⟨u,hu,eq⟩ := (ends ⟨j,hj⟩ r x).2
    have hit := (layers j).terminal_row (s:=(key ⟨j,hj⟩ r).1) (r:=r) hu
    change ((layers j).rows (key ⟨j,hj⟩ r).1).tip r u = _ at eq
    rw [eq] at hit
    exact ⟨_,_,_,hit⟩
  path := by intro x _ r j _ s i u h; rfl

theorem cell (x : Int) (hx : 0 ≤ x ∧ x ≤ 1) : H.cell key x :=
  ⟨hx,fun j r => ends j r x⟩

theorem conflict : H.InternalAt key 0 :=
  ⟨0,0,false,false,true,0,0,rfl,Or.inl rfl,
   cell 0 (by decide),cell 0 (by decide),by decide,by decide⟩

theorem image (r : Bool) (u : Int) :
    H.imageAt key 0 r u ↔ u = -2 ∨ u = 0 := by
  apply Iff.trans (H.imageAt_iff key 0 r u)
  constructor
  · rintro ⟨_,x,hx,ex⟩
    have bound : 0 ≤ x ∧ x ≤ 1 := hx.1
    change 2*x = -u at ex
    omega
  · intro h
    refine ⟨Or.inl rfl,?_⟩
    rcases h with rfl|rfl
    · exact ⟨1,cell 1 (by decide),by change (2 : Int)*1 = -(-2); decide⟩
    · exact ⟨0,cell 0 (by decide),by change (2 : Int)*0 = -0; decide⟩

def both (u : Int) : Prop := H.imageAt key 0 false u ∧ H.imageAt key 0 true u

theorem gap : both (-2) ∧ both 0 ∧ ¬ both (-1) := by
  simp only [both,image]
  decide

theorem nonconvex : ¬ ConvexI both :=
  fun h => gap.2.2 (h gap.1 gap.2.1 (by decide) (by decide))

theorem not_full : ¬ H.FullLegs := by
  intro full
  have c := H.imageAt_convex full key 0
  exact nonconvex (fun _ _ _ a b ab bc =>
    ⟨c false a.1 b.1 ab bc,c true a.2 b.2 ab bc⟩)

end MISR.Walk.Overlay.GapExample
