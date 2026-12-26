module
public import EndMissingBase

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndMissing
open EndFiber
variable {P X : Type} [LE X] {T : Transfer P X} {S : Strip X P X} {V : X → Prop}
    {next : Copy P X → Option (Copy P X)} {p : Bool}

namespace Data
variable (D : Data T S V next) (alive : Present T S V p)

noncomputable def chart (i : Nat) :
    PortChart T V (fun x => S.orientedEntry p x (min i (depth alive))) :=
  Classical.choice <| D.geometry p _ (Nat.le_trans (Nat.min_le_right _ _) (depth_le alive))
    (fun _ hx => ((D.reach alive hx (Nat.le_trans (Nat.min_le_right i _) (depth_le alive))).mpr
      (Nat.min_le_right _ _)).1)

theorem send_chart {x : X} (hx : V x) {i : Nat} (hi : i ≤ depth alive) :
    T.send (S.orientedEntry p x i) =
      some (((D.chart alive i).panel,(D.chart alive i).level x),(D.chart alive i).port) :=
  (congrArg (fun j => T.send (S.orientedEntry p x j)) (Nat.min_eq_left hi).symm).trans
    ((D.chart alive i).sent _ hx)

theorem chart_inj {x y : X} (hx : V x) (hy : V y) {i : Nat}
    (hi : i ≤ depth alive) (eq : (D.chart alive i).level x = (D.chart alive i).level y) : x = y := by
  have a := D.send_chart alive hx hi
  rw [eq] at a
  have old := T.inj _ _ _ a (D.send_chart alive hy hi)
  have e := congrArg Prod.fst old
  rw [origin_vertex,origin_vertex] at e
  exact S.inject (origin S p i) (origin_le S p (Nat.le_trans hi (depth_le alive)))
    x y (D.inside x hx) (D.inside y hy) (congrArg Prod.snd e)

/-- The endpoint copy is retained even if its opposite is absent.
No chart at the missing end is needed. -/
noncomputable def strip : Strip X P X where
  dom := V
  convex := D.convex
  d := depth alive
  panel i := (D.chart alive i).panel
  level i := (D.chart alive i).level
  port i := (D.chart alive i).port
  oriented i _ := (D.chart alive i).orient
  inject _ hi _ _ hx hy eq := D.chart_inj alive hx hy hi eq
  image i _ := (D.chart alive i).image
  cyclic := false

theorem arrive {x : X} (hx : V x) {i : Nat} (hi : i ≤ depth alive) :
    T.send (S.orientedEntry p x i) = some ((D.strip alive).entry x i) := D.send_chart alive hx hi

theorem depart {x : X} (hx : V x) {i : Nat} (hi : i < depth alive) :
    T.send (flip (S.orientedEntry p x i)) = some (flip ((D.strip alive).entry x i)) := by
  obtain ⟨a,e,f⟩ := ((D.reach alive hx (depth_le alive)).mpr (Nat.le_refl _)).2 i hi
  rw [Option.some.inj (e.symm.trans (D.arrive alive hx (Nat.le_of_lt hi)))] at f
  exact f

theorem edge {x : X} (hx : V x) {z w : Copy P X}
    (a : (D.strip alive).Adj x z w) : T.image (InRow S V) (z,w) := by
  obtain ⟨i,hi,un⟩ := a
  have le : i < S.d := Nat.lt_of_lt_of_le hi (depth_le alive)
  rcases un with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨(_, _),⟨x,hx,D.inside x hx,?_⟩,D.depart alive hx hi,D.arrive alive hx hi⟩
    exact (S.orAdj_iff p x _ _).mp ⟨i,le,.inl ⟨rfl,rfl⟩⟩
  · refine ⟨(_, _),⟨x,hx,D.inside x hx,?_⟩,D.arrive alive hx hi,D.depart alive hx hi⟩
    exact (S.orAdj_iff p x _ _).mp ⟨i,le,.inr ⟨rfl,rfl⟩⟩

theorem linked : (D.strip alive).Linked next := by
  intro x hx i hi
  have adj : (D.strip alive).Adj x (flip ((D.strip alive).entry x i))
      ((D.strip alive).entry x (i+1)) := ⟨i,hi,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨e,prim,sent⟩ := D.edge alive hx adj
  exact D.links e _ prim sent

theorem singleton {x : X} (hx : V x) (miss : T.send (flip (S.tip p x)) = none) :
    (D.strip alive).d = 0 ∧
    T.send (S.tip p x) = some ((D.strip alive).entry x 0) ∧
    (D.strip alive).dom x := by
  refine ⟨?_,by rw [← S.orientedEntry_start]; exact D.arrive alive hx (Nat.zero_le _),hx⟩
  apply Nat.eq_zero_of_not_pos
  intro pos
  have bad := D.depart alive hx pos
  rw [S.orientedEntry_start,miss] at bad
  contradiction

end Data

namespace Data
variable {N : Nat} {mate : Copy P X → Option (Copy P X)}
    (G : Layer X P X N mate) (s : Fin N) (A : Data T (G.rows s) V next)
    (yes : Present T (G.rows s) V p)

noncomputable def layer : Layer X P X 1 next where
  rows _ := A.strip yes
  separate := by
    intro u i v j x y hi hj hx hy diff eq
    have old := T.level _ _ _ _ (A.arrive yes hx hi) (A.arrive yes hy hj) eq
    rw [origin_vertex,origin_vertex] at old
    have l := Nat.le_trans hi (depth_le yes)
    have r := Nat.le_trans hj (depth_le yes)
    obtain ⟨_,same,_⟩ := G.row_unique (s:=s) (t:=s)
      ⟨origin_le _ p l,A.inside _ hx,old⟩ ⟨origin_le _ p r,A.inside _ hy,rfl⟩
    have ij : i = j := by
      cases p
      · exact same
      · change (G.rows s).d - i = (G.rows s).d - j at same
        omega
    exact diff.elim (fun ne => ne (Subsingleton.elim _ _)) (fun ne => ne ij)
  links _ := A.linked yes
  cyclicWords _ _ := False

end Data

end MISR.Walk.Overlay.Cyclic.EndMissing

