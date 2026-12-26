module
public import DecisionResult
public import MissingFull
public import ReversedPath

/-! # The decision table on two tied versions of the one-row example -/
@[expose] public section
namespace MISR.Walk.Overlay.PathExample
open Plan

theorem singleton_full : plan.Full := by
  rintro ⟨⟨i,s⟩,_,G,hG⟩
  have e := ((pieces i s G).mp hG).2.2
  subst G
  intro r
  rintro x y z ⟨u,d,rfl⟩ ⟨v,g,rfl⟩ xy yz
  have hu : u = 0 := d
  have hv : v = 0 := g
  subst u v
  exact ⟨0,rfl,Std.le_antisymm xy yz⟩

noncomputable def table : plan.DecisionData := by
  let h := plan.population (List.finRange 5) List.mem_finRange
  exact ⟨by decide,singleton_full,h.choose,h.choose_spec.1,h.choose_spec.2⟩

theorem both_labels :
    table.label (table.key center) false = some (first.atom,true) ∧
    table.label (table.key center) true = some (last.atom,false) := by
  constructor
  · apply (table.label_iff (table.owns center) false _).mpr
    apply (Leg.visit_iff table.pos policy center false (first.atom,true)).mpr
    exact ⟨0,first.live,1,opposite_iff (p:=center) (d:=first)
      (r:=false) (s:=true) (k:=1) |>.mpr (left 1)⟩
  · apply (table.label_iff (table.owns center) true _).mpr
    apply (Leg.visit_iff table.pos policy center true (last.atom,false)).mpr
    exact ⟨0,last.live,1,opposite_iff (p:=center) (d:=last)
      (r:=true) (s:=false) (k:=1) |>.mpr (right 1)⟩

theorem least_tied (r : Bool) : table.omitAt (table.key center) r = 0 := by
  let e : plan.Leg := (center.atom,r)
  have lo := (e.winner_spec table.pos).2 0 rfl
  change e.winner table.pos = 0
  exact Fin.ext (Nat.eq_zero_of_le_zero lo)

end MISR.Walk.Overlay.PathExample
