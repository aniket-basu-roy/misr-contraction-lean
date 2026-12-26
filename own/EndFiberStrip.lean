module
public import EndFiberBase

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndFiber
variable {P X : Type} [LE X]

/-- Original row index corresponding to one inward path. -/
def origin (S : Strip X P X) (r : Bool) (i : Nat) := if r then S.d - i else i

theorem origin_le (S : Strip X P X) (r : Bool) {i : Nat} (h : i ≤ S.d) :
    origin S r i ≤ S.d := by cases r <;> simp [origin,h]

theorem origin_vertex (S : Strip X P X) (r : Bool) (i : Nat) (x : X) :
    (S.orientedEntry r x i).1 = (S.entry x (origin S r i)).1 := by cases r <;> rfl

namespace Data
variable {T : Transfer P X} {S : Strip X P X} {V : X → Prop}
    {next : Copy P X → Option (Copy P X)} (D : Data T S V next)

noncomputable def chart (r : Bool) (i : Nat) :
    PortChart T V (fun x => S.orientedEntry r x (min i (D.depth r))) :=
  Classical.choice <| D.geometry r _ (Nat.le_trans (Nat.min_le_right _ _) (D.depth_le r))
    fun _ hx => ((D.reaches_iff r hx (Nat.le_trans (Nat.min_le_right i _) (D.depth_le r))).mpr
      (Nat.min_le_right _ _)).1

theorem send_chart (r : Bool) {x : X} (hx : V x) {i : Nat} (hi : i ≤ D.depth r) :
    T.send (S.orientedEntry r x i) =
      some (((D.chart r i).panel,(D.chart r i).level x),(D.chart r i).port) := by
  have eq := (D.chart r i).sent x hx
  exact (congrArg (fun j => T.send (S.orientedEntry r x j)) (Nat.min_eq_left hi).symm).trans eq

theorem chart_inj (r : Bool) {x y : X} (hx : V x) (hy : V y) {i : Nat}
    (hi : i ≤ D.depth r) (eq : (D.chart r i).level x = (D.chart r i).level y) : x = y := by
  have a := D.send_chart r hx hi
  rw [eq] at a
  have old := T.inj _ _ _ a (D.send_chart r hy hi)
  have e := congrArg Prod.fst old
  rw [origin_vertex,origin_vertex] at e
  exact S.inject (origin S r i) (origin_le S r (Nat.le_trans hi (D.depth_le r)))
    x y (D.inside x hx) (D.inside y hy) (congrArg Prod.snd e)

/-- The maximal transferred path starting at a tip. Its first row
exists even if the very first switch is split. -/
noncomputable def strip (r : Bool) : Strip X P X where
  dom := V
  convex := D.convex
  d := D.depth r
  panel := fun i => (D.chart r i).panel
  level := fun i => (D.chart r i).level
  port := fun i => (D.chart r i).port
  oriented := fun i _ => (D.chart r i).orient
  inject := fun _ hi _ _ hx hy eq => D.chart_inj r hx hy hi eq
  image := fun i _ => (D.chart r i).image
  cyclic := false

theorem arrive (r : Bool) {x : X} (hx : V x) {i : Nat} (hi : i ≤ D.depth r) :
    T.send (S.orientedEntry r x i) = some ((D.strip r).entry x i) := D.send_chart r hx hi

theorem depart (r : Bool) {x : X} (hx : V x) {i : Nat} (hi : i < D.depth r) :
    T.send (flip (S.orientedEntry r x i)) = some (flip ((D.strip r).entry x i)) := by
  obtain ⟨a,e,f⟩ := ((D.reaches_iff r hx (D.depth_le r)).mpr (Nat.le_refl _)).2 i hi
  rw [Option.some.inj (e.symm.trans (D.arrive r hx (Nat.le_of_lt hi)))] at f
  exact f

theorem edge (r : Bool) {x : X} (hx : V x) {z w : Copy P X}
    (a : (D.strip r).Adj x z w) : T.image (InRow S V) (z,w) := by
  obtain ⟨i,hi,un⟩ := a
  have le : i < S.d := Nat.lt_of_lt_of_le hi (D.depth_le r)
  rcases un with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨(_, _),⟨x,hx,D.inside x hx,?_⟩,D.depart r hx hi,D.arrive r hx hi⟩
    exact (S.orAdj_iff r x _ _).mp ⟨i,le,.inl ⟨rfl,rfl⟩⟩
  · refine ⟨(_, _),⟨x,hx,D.inside x hx,?_⟩,D.arrive r hx hi,D.depart r hx hi⟩
    exact (S.orAdj_iff r x _ _).mp ⟨i,le,.inr ⟨rfl,rfl⟩⟩

theorem linked (r : Bool) : (D.strip r).Linked next := by
  intro x hx i hi
  have adj : (D.strip r).Adj x (flip ((D.strip r).entry x i)) ((D.strip r).entry x (i+1)) :=
    ⟨i,hi,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨e,prim,sent⟩ := D.edge r hx adj
  exact D.links e _ prim sent

end Data

end MISR.Walk.Overlay.Cyclic.EndFiber

