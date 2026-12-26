module
public import MeetOverlay
public import DecisionRank

/-! # A single partition on each original residual parameter

Both legs contribute observations on the same parameter. Only the
original residual tracks occur in those observations. The definition
never inspects a subdivision or a winning status of a neighboring atom.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

structure DecisionData (B : Plan J X m L) where
  pos : 0 < m
  full : B.Full
  atoms : List B.Atom
  nd : atoms.Nodup
  all : ∀ a, a ∈ atoms

abbrev Key (B : Plan J X m L) := B.Atom × Nat

namespace DecisionData
variable (D : DecisionData B)

noncomputable def observations (a : B.Atom) : List (Bool × B.Leg) :=
  (Leg.hits D.pos D.atoms (a,false)).map (fun e => (false,e)) ++
  (Leg.hits D.pos D.atoms (a,true)).map (fun e => (true,e))

theorem observation_length (a : B.Atom) :
    (D.observations a).length = (Leg.hits D.pos D.atoms (a,false)).length +
      (Leg.hits D.pos D.atoms (a,true)).length := by
  simp only [observations,List.length_append,List.length_map]

def test (a : B.Atom) (w : Bool × B.Leg) := Leg.Visit D.pos (B:=B) (a,w.1) w.2

theorem observed {a : B.Atom} {w : Bool × B.Leg} {x : X} (h : D.test a w x) :
    w ∈ D.observations a := by
  have mem := Leg.visit_mem D.pos D.atoms D.all h
  obtain ⟨r,e⟩ := w
  cases r
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨e,mem,rfl⟩)

variable [Std.IsLinearOrder X]

theorem rank_exists (a : B.Atom) :
    ∃ r : X → Nat, (∀ x, r x ≤ 2*(D.observations a).length) ∧
      (∀ x y, x ≤ y → r x ≤ r y) ∧
      ∀ x y, a.dom x → a.dom y → r x = r y → ∀ w, D.test a w x ↔ D.test a w y := by
  obtain ⟨r,upper,mono,same⟩ := decision_rank a.dom a.piece.pair.convex (D.observations a)
    (D.test a) (fun w => Leg.visit_convex D.pos D.full (a,w.1) w.2)
  exact ⟨r,upper,mono,fun x y hx hy eq w =>
    ⟨fun h => (same x y hx hy eq w (D.observed h)).mp h,
      fun h => (same x y hx hy eq w (D.observed h)).mpr h⟩⟩

noncomputable def rank (a : B.Atom) := (D.rank_exists a).choose

theorem bound (a : B.Atom) (x : X) : D.rank a x ≤ 2*(D.observations a).length :=
  (D.rank_exists a).choose_spec.1 x

theorem mono (a : B.Atom) (x y : X) (h : x ≤ y) : D.rank a x ≤ D.rank a y :=
  (D.rank_exists a).choose_spec.2.1 x y h

def cell (k : B.Key) (x : X) := k.1.dom x ∧ D.rank k.1 x = k.2

theorem convex (k : B.Key) : ConvexI (D.cell k) :=
  rank_convex (D:=k.1.dom) k.1.piece.pair.convex (D.mono k.1) k.2

theorem constant {k : B.Key} {x y : X} (hx : D.cell k x) (hy : D.cell k y)
    (r : Bool) (e : B.Leg) :
    Leg.Visit D.pos (B:=B) (k.1,r) e x ↔ Leg.Visit D.pos (B:=B) (k.1,r) e y :=
  (D.rank_exists k.1).choose_spec.2.2 x y hx.1 hy.1 (hx.2.trans hy.2.symm) (r,e)

noncomputable def indices (a : B.Atom) : List Nat := by
  classical
  exact (List.range (2*(D.observations a).length+1)).filter fun i =>
    decide (∃ x, D.cell (a,i) x)

theorem indices_spec (a : B.Atom) (i : Nat) :
    i ∈ D.indices a ↔ ∃ x, D.cell (a,i) x := by
  classical
  rw [indices,List.mem_filter,decide_eq_true_eq,List.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,_,hx⟩ := h
  change D.rank a x = i at hx
  exact Nat.lt_succ_of_le (hx ▸ D.bound a x)

theorem indices_nd (a : B.Atom) : (D.indices a).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem indices_cap (a : B.Atom) : (D.indices a).length ≤ 2*(D.observations a).length+1 := by
  unfold indices
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

noncomputable def keys : List B.Key :=
  D.atoms.flatMap fun a => (D.indices a).map (fun i => (a,i))

theorem mem_keys (k : B.Key) : k ∈ D.keys ↔ ∃ x, D.cell k x := by
  obtain ⟨a,i⟩ := k
  rw [keys,List.mem_flatMap]
  constructor
  · rintro ⟨b,_,h⟩
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    cases eq
    exact (D.indices_spec _ _).mp hj
  · exact fun h => ⟨a,D.all a,List.mem_map.mpr ⟨i,(D.indices_spec a i).mpr h,rfl⟩⟩

theorem nodup : D.keys.Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro a _
    exact List.pairwise_map.mpr
      (List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) (D.indices_nd a))
  · refine List.Pairwise.imp ?_ D.nd
    intro a b ne k hk g hg eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    exact ne (congrArg Prod.fst eq)

noncomputable def key (p : B.Point) : B.Key := (p.atom,D.rank p.atom p.t)

theorem owns (p : B.Point) : D.cell (D.key p) p.t := ⟨p.live,rfl⟩

theorem listed (p : B.Point) : D.key p ∈ D.keys := (D.mem_keys _).mpr ⟨_,D.owns p⟩

theorem unique (p : B.Point) {k : B.Key} (a : p.atom = k.1) (h : D.cell k p.t) :
    D.key p = k := Prod.ext a (by change D.rank p.atom p.t = k.2; rw [a,h.2])

/-- Sum the local budgets with the original terminal list on the right.
Induction ranges over arbitrary sublists. The overlay is kept fixed. -/
theorem aggregate (l : List B.Atom) :
    (l.flatMap fun a => (D.indices a).map (fun i => (a,i))).length ≤
      l.length + 2*((legs l).map fun e => (Leg.hits D.pos D.atoms e).length).sum := by
  induction l with
  | nil => simp [legs]
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,legs_cons,
      List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    have h := D.indices_cap a
    rw [D.observation_length] at h
    omega

theorem count [LT X] [Std.LawfulOrderLT X] : D.keys.length ≤ 9*D.atoms.length := by
  have a := D.aggregate D.atoms
  have b := Leg.sum_hits D.pos D.atoms D.full D.nd
  unfold keys
  omega

end DecisionData
end MISR.Walk.Overlay.Plan
