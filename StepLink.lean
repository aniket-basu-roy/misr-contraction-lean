module
public import BirthResult
@[expose] public section

/-! Recover the native step from the physical return and interpolate its
pending addresses on the whole geometric atom, including auxiliary points. -/
namespace MISR.Walk.Overlay.Plan.Round
open MISR.Integration.Destination Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Marked Opened

variable {m n : ℕ} {J : Type} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {B : Plan J ℝ m L} (R : Round B)
    (a : Label J m n) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : MISR.Walk.Marked.Complete ℝ)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res)

theorem stepLink :
    let S := R.system a A c ts res eq
    ∀ (b : {b // (A.candidates c ts res).keep b}) (l r : ℕ) (x y : ℝ),
    l < S.width b → r < S.width b → (S.grid b).Own l x → (S.grid b).Own r y →
    ReturnAt B a (S.pin b true x, S.pin b false y) → (S.grid b).f x = y := by
  intro S b l r x y hl hr hx hy ret
  let C := A.candidates c ts res
  let D := R.openedBlocks a A c ts res eq
  obtain ⟨t,u,both,fromX,fromY⟩ := ret
  have ht := ((B.batch a).closed u t (both u)).1
  obtain ⟨dx,cx,_,tx⟩ := R.pin_address a A c ts res eq b l x hl hx true
  obtain ⟨dy,cy,_,ty⟩ := R.pin_address a A c ts res eq b r y hr hy false
  have left := B.identify (a:=a) (b:=a) dx ht (tx.trans fromX.symm)
  have right := B.identify (a:=a) (b:=a) dy ht (ty.trans fromY.symm)
  have leg : legAt (D.start b) false = (!legAt (D.start b) true) :=
    right.2.1.trans (congrArg (!·) left.2.1.symm)
  have ax : (B.pending a.1).coordinate j (!(C.start b.val)) t ht = x :=
    ((B.pending a.1).coordinate_congr j _ dx ht left.2.2).symm.trans cx
  have ay : (B.pending a.1).coordinate j (!(!(C.start b.val))) t ht = y := by
    change (B.pending a.1).coordinate j (!legAt (D.start b) true) t ht = y
    rw [← leg]
    exact ((B.pending a.1).coordinate_congr j _ dy ht right.2.2).symm.trans cy
  exact ((C.extends_on b.val x ⟨t,ht,ax⟩).symm.trans (by
    rw [← ax,C.conflict.rho_coordinate]
    exact ay))

theorem addrBetween :
    let S := R.system a A c ts res eq
    ∀ (b : {b // (A.candidates c ts res).keep b}) (l r : ℕ) (x y : ℝ),
    l < S.width b → r < S.width b → (S.grid b).Own l x → (S.grid b).Own r y →
    ∀ t, min (A.conflict.addr false x) (A.conflict.addr false y) ≤ t →
      t ≤ max (A.conflict.addr false x) (A.conflict.addr false y) →
      ∃ v, min x y ≤ v ∧ v ≤ max x y ∧ A.conflict.addr false v = t := by
  intro S b l r x y hl hr hx hy t lo hi
  let H := B.pending a.1
  let u := A.conflict.addr false x
  let v := A.conflict.addr false y
  have ux : H.overlap a.2 j x := b.property x ⟨l,hl,hx⟩
  have vy : H.overlap a.2 j y := b.property y ⟨r,hr,hy⟩
  obtain ⟨hu,ex⟩ := A.conflict.addr_spec false ux.1
  obtain ⟨hv,ey⟩ := A.conflict.addr_spec false vy.1
  have between : (u ≤ t ∧ t ≤ v) ∨ (v ≤ t ∧ t ≤ u) := by
    rcases le_total u v with le|le
    · exact .inl ⟨(min_eq_left le).symm.le.trans lo,hi.trans (max_eq_right le).le⟩
    · exact .inr ⟨(min_eq_right le).symm.le.trans lo,hi.trans (max_eq_left le).le⟩
  have ht : H.cell a.2 t := by
    rcases between with b|b
    · exact H.cell_convex a.2 hu hv b.1 b.2
    · exact H.cell_convex a.2 hv hu b.1 b.2
  refine ⟨H.coordinate j false t ht,?_,?_,A.conflict.addr_of_coordinate false ht⟩
  · rw [← ex,← ey]
    rcases H.coordinate_order a.2 j false with up|down <;> rcases between with g|g
    · exact (min_le_left _ _).trans (up u t hu ht g.1)
    · exact (min_le_right _ _).trans (up v t hv ht g.1)
    · exact (min_le_right _ _).trans (down t v ht hv g.2)
    · exact (min_le_left _ _).trans (down t u ht hu g.2)
  · rw [← ex,← ey]
    rcases H.coordinate_order a.2 j false with up|down <;> rcases between with g|g
    · exact (up t v ht hv g.2).trans (le_max_right _ _)
    · exact (up t u ht hu g.2).trans (le_max_left _ _)
    · exact (down u t hu ht g.1).trans (le_max_left _ _)
    · exact (down v t hv ht g.1).trans (le_max_right _ _)

end MISR.Walk.Overlay.Plan.Round
