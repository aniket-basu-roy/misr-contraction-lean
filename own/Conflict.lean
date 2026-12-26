module
public import Coordinate

/-!
# Physical conflicts and opposite slots

An internal conflict may involve the same pending pair twice. The names
of the two legs in a physical witness are initially unrestricted. Slot
uniqueness forces these names to differ, even on a one-row strip.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
    (H : Pending D m L)

/-- A path with both ends in the atom, at the same strip parameter.
No distinctness assumptions on the parameters or the legs. -/
def InternalAt (s : Signature m N) (j : Fin m) : Prop :=
  ∃ (k : Fin N) (u : U) (b r t : Bool) (x y : D),
    ((L j.val).rows k).cyclic = false ∧ ((L j.val).rows k).dom u ∧
    H.cell s x ∧ H.cell s y ∧
    ((L j.val).rows k).tip b u = H.pair.tip r x ∧
    ((L j.val).rows k).tip (!b) u = H.pair.tip t y

def Internal (s : Signature m N) : Prop := ∃ j, H.InternalAt s j

theorem identify_tip {s : Signature m N} {x : D} (hx : H.cell s x)
    (j : Fin m) (r : Bool) {k : Fin N} {b : Bool} {u : U}
    (hu : ((L j.val).rows k).dom u)
    (e : ((L j.val).rows k).tip b u = H.pair.tip r x) :
    s j r = (k,b) ∧ H.coordinate j r x hx = u := by
  have row := (L j.val).terminal_row (s := k) (r := b) hu
  rw [e] at row
  have path := H.path x hx.1 r _ j.isLt k _ u row
  have own := Classical.choose_spec (H.incident hx j r)
  exact ⟨(own.2.2.2 (k,b) ⟨path,u,hu,e⟩).symm,(own.2.2.1 k _ u row).2.2.symm⟩

theorem internalAt_iff (s : Signature m N) (j : Fin m) :
    H.InternalAt s j ↔
    (s j false).1 = (s j true).1 ∧ (s j true).2 = !(s j false).2 ∧
      ∃ x y, ∃ hx : H.cell s x, ∃ hy : H.cell s y,
        H.coordinate j false x hx = H.coordinate j true y hy := by
  constructor
  · rintro ⟨k,u,b,r,t,x,y,_,hu,hx,hy,ex,ey⟩
    obtain ⟨sx,cx⟩ := H.identify_tip hx j r hu ex
    obtain ⟨sy,cy⟩ := H.identify_tip hy j t hu ey
    have diff : r ≠ t := by
      rintro rfl
      have impossible : b = !b := congrArg Prod.snd (sx.symm.trans sy)
      cases b <;> contradiction
    cases r <;> cases t
    · exact False.elim (diff rfl)
    · exact ⟨by rw [sx,sy],by rw [sx,sy],x,y,hx,hy,cx.trans cy.symm⟩
    · exact ⟨by rw [sx,sy],by simp [sx,sy],y,x,hy,hx,cy.trans cx.symm⟩
    · exact False.elim (diff rfl)
  · rintro ⟨strip,slot,x,y,hx,hy,e⟩
    have ax := Classical.choose_spec (H.incident hx j false)
    have ay := Classical.choose_spec (H.incident hy j true)
    refine ⟨(s j false).1,H.coordinate j false x hx,(s j false).2,false,true,x,y,
       (hx.2 j false).1,ax.1,hx,hy,ax.2.1,?_⟩
    rw [strip,← slot,e]
    exact ay.2.1

theorem internal_iff (s : Signature m N) :
    H.Internal s ↔ ∃ j : Fin m,
    (s j false).1 = (s j true).1 ∧ (s j true).2 = !(s j false).2 ∧
      ∃ x y, ∃ hx : H.cell s x, ∃ hy : H.cell s y,
        H.coordinate j false x hx = H.coordinate j true y hy :=
  exists_congr (H.internalAt_iff s)

end MISR.Walk.Overlay.Pending
