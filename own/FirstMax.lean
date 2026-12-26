module
public import RoundSelection

/-! # Least maximizing version, fixed on a complete terminal interval -/
@[expose] public section
namespace MISR.Walk.Overlay

theorem first_max {m : Nat} (pos : 0 < m) (f : Fin m → Nat) :
    ∃ i, (∀ j, f j ≤ f i) ∧ (∀ j, f j = f i → i ≤ j) := by
  let l := List.finRange m
  have h0 : (⟨0,pos⟩ : Fin m) ∈ l := List.mem_finRange _
  cases h : (l.map f).max? with
  | none =>
    have a : f ⟨0,pos⟩ ∈ l.map f := List.mem_map.mpr ⟨_,h0,rfl⟩
    rw [List.max?_eq_none_iff.mp h] at a
    contradiction
  | some n =>
    obtain ⟨e,upper⟩ := List.max?_eq_some_iff.mp h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp e
    let t := l.filter fun i => decide (f i = n)
    have mem (i : Fin m) : i ∈ t ↔ f i = n := by simp [t,l,List.mem_finRange]
    cases g : (t.map Fin.val).min? with
    | none =>
      have a : j.val ∈ t.map Fin.val := List.mem_map.mpr ⟨j,(mem j).mpr eq,rfl⟩
      rw [List.min?_eq_none_iff.mp g] at a
      contradiction
    | some v =>
      obtain ⟨a,b⟩ := List.min?_eq_some_iff.mp g
      obtain ⟨i,ia,rfl⟩ := List.mem_map.mp a
      have hi := (mem i).mp ia
      refine ⟨i,fun u => ?_,fun u hu => b u.val (List.mem_map.mpr ⟨u,(mem _).mpr (hu.trans hi),rfl⟩)⟩
      rw [hi]
      exact upper _ (List.mem_map.mpr ⟨u,List.mem_finRange _,rfl⟩)

/-- The path between given endpoints attains the slot length. -/
theorem Layer.Across.attains {X P : Type} [LE X] {N : Nat} {mate : Copy P X → Option (Copy P X)}
    {D : Layer X P X N mate} {a b : Copy P X} (h : D.Across a b) :
    ∃ w, Follows (matchOf mate) a w ∧ terminal (matchOf mate) a w = b ∧
      ∀ v, D.offer v → Follows (matchOf mate) a v → v.length ≤ w.length := by
  obtain ⟨k,u,r,hk,hu,rfl,rfl⟩ := h
  let w := outward (matchOf mate) ((D.rows k).entry u) (D.rows k).d r
  refine ⟨w,?_,?_,?_⟩
  · rw [Strip.tip_eq _ mate]
    exact outward_follows flip_flip (D.links k u hu) r
  · rw [Strip.tip_eq _ mate,Strip.tip_eq _ mate]
    exact outward_terminal flip_flip (D.links k u hu) r
  · unfold w
    rw [outward_length]
    exact D.outward_bound (l:=(k,r)) ⟨hk,u,hu,rfl⟩

namespace Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

abbrev Leg (B : Plan J X m L) := B.Atom × Bool

def Leg.len (e : B.Leg) (k : Fin m) := span e.1.parent.2 e.2 k L

noncomputable def Leg.winner (e : B.Leg) (pos : 0 < m) := (first_max pos e.len).choose

theorem Leg.winner_spec (e : B.Leg) (pos : 0 < m) :
    (∀ j, e.len j ≤ e.len (e.winner pos)) ∧
    (∀ j, e.len j = e.len (e.winner pos) → e.winner pos ≤ j) :=
  (first_max pos e.len).choose_spec

def Atom.dom (a : B.Atom) := a.piece.pair.dom

theorem Atom.cell (a : B.Atom) {x : X} (hx : a.dom x) :
    a.piece.cell a.parent.2 x := Point.cell ⟨a,x,hx⟩

theorem Atom.cell_iff (a : B.Atom) (x : X) :
    a.piece.cell a.parent.2 x ↔ a.dom x := ⟨And.left,a.cell⟩

theorem Leg.best (e : B.Leg) (pos : 0 < m) {x : X} (hx : e.1.dom x) :
    e.1.piece.best x e.2 (e.winner pos) :=
  (e.1.piece.best_iff (e.1.cell hx) _ _).mpr (e.winner_spec pos).1

/-- The maximizing terminal may have an opposite end that is matched
elsewhere. Only the proposed competing end y needs global freedom. -/
theorem Leg.detect (e : B.Leg) (pos : 0 < m) {x : X} (hx : e.1.dom x)
    {z y : Copy P X} (far : (L (e.winner pos).val).Across (e.1.piece.pair.tip e.2 x) z)
    (free : mate y = none) :
    (∃ k : Fin m, (L k.val).Across (e.1.piece.pair.tip e.2 x) y) ↔ z = y := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨u,hu,fu,last⟩ := h.word
    obtain ⟨v,fv,endv,upper⟩ := far.attains
    obtain ⟨w,hw,fw,mx⟩ := e.best pos hx
    have bound := Nat.le_trans (mx k.val k.isLt u hu fu) (upper w hw fw)
    have same := TerminalTrace.stopped_eq fu fv (by rw [last]; exact free) bound
    rw [same,last] at endv
    exact endv.symm
  · rintro rfl
    exact ⟨_,far⟩

end Plan
end MISR.Walk.Overlay
