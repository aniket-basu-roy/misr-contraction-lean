module
public import EndFiberStrip

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndFiber
variable {P X : Type}

/-- Two opposite copies transferred to the same vertex must still
be an opposite pair. -/
theorem coincident {T : Transfer P X} {c y z : Copy P X}
    (h : T.send c = some y) (g : T.send (flip c) = some z)
    (eq : y.1 = z.1) : Joined T.send c := by
  have ne : y.2 ≠ z.2 := by
    intro same
    have bad := T.inj _ _ _ h (g.trans (congrArg some (Prod.ext eq same).symm))
    have p : c.2 = !c.2 := congrArg Prod.snd bad
    cases hc : c.2 <;> simp [hc] at p
  have e : flip y = z := by
    refine Prod.ext eq ?_
    change (!y.2) = z.2
    cases a : y.2 <;> cases b : z.2 <;> simp_all
  exact ⟨y,h,e.symm ▸ g⟩

namespace Data
variable [LE X]
variable {T : Transfer P X} {S : Strip X P X} {V : X → Prop}
    {next : Copy P X → Option (Copy P X)} (D : Data T S V next)

/-- A common image in the left and right traces would give all
switches even when their last rows coincide. -/
theorem apart {x : X} (hx : V x) {i j : Nat} (hi : i ≤ D.depth false)
    (hj : j ≤ D.depth true) (same : i = S.d-j)
    (eq : ((D.strip false).entry x i).1 = ((D.strip true).entry x j).1) : False := by
  have a : T.send (S.entry x i) = some ((D.strip false).entry x i) := D.arrive false hx hi
  have b : T.send (flip (S.entry x (S.d-j))) = some ((D.strip true).entry x j) :=
    D.arrive true hx hj
  rw [← same] at b
  have center := coincident a b eq
  obtain ⟨k,hk,fail⟩ := D.broken _ hx (D.inside _ hx)
  apply fail
  rcases Nat.lt_trichotomy k i with l|e|g
  · exact ((D.reaches_iff false hx (Nat.le_trans hi (D.depth_le false))).mpr hi).2 k l
  · rwa [e]
  · have rev := ((D.reaches_iff true hx (Nat.le_trans hj (D.depth_le true))).mpr hj).2
      (S.d-k) (by omega)
    simpa only [Strip.orientedEntry,ite_true,joined_flip,show S.d-(S.d-k) = k by omega] using rev

theorem same_row {r q : Bool} {x : X} (hx : V x) {i j : Nat}
    (hi : i ≤ D.depth r) (hj : j ≤ D.depth q)
    (same : origin S r i = origin S q j)
    (eq : ((D.strip r).entry x i).1 = ((D.strip q).entry x j).1) :
    r = q ∧ i = j := by
  have left := Nat.le_trans hi (D.depth_le r)
  have right := Nat.le_trans hj (D.depth_le q)
  cases r <;> cases q
  · exact ⟨rfl,same⟩
  · exact False.elim (D.apart hx hi hj same eq)
  · exact False.elim (D.apart hx hj hi same.symm eq.symm)
  · change S.d-i = S.d-j at same
    exact ⟨rfl,by omega⟩

variable {N : Nat} {mate : Copy P X → Option (Copy P X)}
    (G : Layer X P X N mate) (s : Fin N) (A : Data T (G.rows s) V next)

theorem owner {r q : Bool} {x y : X} (hx : V x) (hy : V y) {i j : Nat}
    (hi : i ≤ A.depth r) (hj : j ≤ A.depth q)
    (eq : ((A.strip r).entry x i).1 = ((A.strip q).entry y j).1) :
    r = q ∧ i = j ∧ x = y := by
  have old := T.level _ _ _ _ (A.arrive r hx hi) (A.arrive q hy hj) eq
  rw [origin_vertex,origin_vertex] at old
  obtain ⟨_,same,rfl⟩ := G.row_unique (s:=s) (t:=s)
    ⟨origin_le _ r (Nat.le_trans hi (A.depth_le r)),A.inside _ hx,old⟩
    ⟨origin_le _ q (Nat.le_trans hj (A.depth_le q)),A.inside _ hy,rfl⟩
  obtain ⟨rfl,rfl⟩ := A.same_row hx hi hj same eq
  exact ⟨rfl,rfl,rfl⟩

noncomputable def layer : Layer X P X 2 next where
  rows := fun i => A.strip (side i)
  separate := by
    intro i d j e x y hd he hx hy diff eq
    obtain ⟨st,ij,_⟩ := A.owner G s (r:=side i) (q:=side j) hx hy hd he eq
    have a := congrArg slot st
    rw [slot_side,slot_side] at a
    exact diff.elim (fun bad => bad a) (fun bad => bad ij)
  links := fun i => A.linked (side i)
  cyclicWords := fun _ _ => False

theorem dom (r : Bool) : ((A.layer G s).rows (slot r)).dom = V := rfl

theorem path (i : Fin 2) : ((A.layer G s).rows i).cyclic = false := rfl

theorem tip (r : Bool) {x : X} (h : V x) :
    T.send ((G.rows s).tip r x) = some (((A.layer G s).rows (slot r)).tip false x) := by
  change T.send _ = some ((A.strip (side (slot r))).entry x 0)
  rw [side_slot,← Strip.orientedEntry_start]
  exact A.arrive r h (Nat.zero_le _)

theorem adj (r : Bool) {x : X} {z w : Copy P X} (h : V x)
    (a : ((A.layer G s).rows (slot r)).Adj x z w) :
    T.image (InRow (G.rows s) V) (z,w) := A.edge (side (slot r)) h a

end Data

end MISR.Walk.Overlay.Cyclic.EndFiber

