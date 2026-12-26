module
public import StaggerTests

/-!
# Transfer events in the original physical grid

A closure test uses the closed endpoint hull. The ownership test keeps
the old half-open cell, intersected with the transfer restriction.
The indices are absolute within the original common moving block, even
after an event or display reversal.
-/
@[expose] public section
namespace MISR.Walk.Opened
open Marked

/-- The old zone of a cell identifies precisely its maximal finite chunk.
In particular atCell, cover, listed and small for Marked.Chunk apply
directly to the zone test used in Run.permits. -/
theorem zone_chunk {n p k : Nat} (C : Chunk n p k) {i : Nat} (hi : i < n) :
    zone p k i = zone p k C.lo ↔ C.lo ≤ i ∧ i < C.lo+C.width := by
  constructor
  · intro e
    have left : C.lo ≤ i := by
      by_cases l : i < C.lo
      · exact False.elim ((no_internal_cut e C.lo l (Nat.le_refl _)) (C.left.resolve_left (by omega)))
      · omega
    have h := C.positive
    by_cases r : i < C.lo+C.width
    · exact ⟨left,r⟩
    · exact False.elim ((no_internal_cut e.symm (C.lo+C.width) (by omega) (by omega))
        (C.right.resolve_left (by omega)))
  · rintro ⟨l,r⟩
    exact ((zone_iff l).mpr fun j jl jr => C.intact j jl (by omega)).symm

namespace Grid
variable {X : Type} [LT X] (G : Grid X)

/-- Closed endpoint hull used only for deciding which blocks to open. -/
def hull (i : Nat) (e : X) := ¬ e < G.z i ∧ ¬ G.z (i+1) < e

def marks (n p k a : Nat) (e : X) :=
  ∃ i, i < n ∧ zone p k i = a ∧ G.hull i e

def keeps (V : X → Prop) (n p k a : Nat) (x : X) :=
  ∃ i, i < n ∧ zone p k i = a ∧ G.clipped V i x

theorem hull_endpoint (i j : Nat) : G.hull i (G.z j) ↔ i = j ∨ i+1 = j := by
  constructor
  · rintro ⟨l,r⟩
    have a : ¬ j < i := fun lt => l (G.below_later_mark (G.endpoint j) lt)
    have b : ¬ i+1 < j := fun lt => r (G.below_later_mark (G.endpoint (i+1)) lt)
    omega
  · rintro (rfl | rfl)
    · exact ⟨G.irr _,fun e => G.irr _ (G.trans (G.rise _) e)⟩
    · exact ⟨fun e => G.irr _ (G.trans (G.rise _) e),G.irr _⟩

/-- Includes a mark at the final excluded endpoint of the whole block. -/
theorem marks_endpoint (n p k a j : Nat) : G.marks n p k a (G.z j) ↔
    (j < n ∧ zone p k j = a) ∨ (0 < j ∧ j ≤ n ∧ zone p k (j-1) = a) := by
  constructor
  · rintro ⟨i,hi,ha,h⟩
    rcases (G.hull_endpoint i j).mp h with rfl|rfl
    · exact .inl ⟨hi,ha⟩
    · exact .inr ⟨Nat.succ_pos _,hi,ha⟩
  · rintro (⟨hi,ha⟩|⟨l,r,ha⟩)
    · exact ⟨j,hi,ha,(G.hull_endpoint _ _).mpr (.inl rfl)⟩
    · exact ⟨j-1,by omega,ha,(G.hull_endpoint _ _).mpr (.inr (by omega))⟩

theorem clip_phase (V : X → Prop) (n p k a : Nat) {i : Nat} {x : X} (h : G.Own i x) :
    G.keeps V n p k a x ↔ i < n ∧ zone p k i = a ∧ V x := by
  constructor
  · rintro ⟨j,hj,hz,hx,hv⟩
    obtain rfl := G.owner_unique hx h
    exact ⟨hj,hz,hv⟩
  · exact fun ⟨hi,ha,hv⟩ => ⟨i,hi,ha,h,hv⟩

/-- Both adjacent phases are opened at an internal cut. Only the phase
to its physical right can own the surviving event point. -/
theorem mark_cut {n p k j : Nat} (lo : 0 < j) (hi : j < n) (cut : j % p = k)
    (V : X → Prop) :
    zone p k j = zone p k (j-1)+1 ∧
    (∀ a, G.marks n p k a (G.z j) ↔ a = zone p k (j-1) ∨ a = zone p k j) ∧
    (∀ a, G.keeps V n p k a (G.z j) ↔ a = zone p k j ∧ V (G.z j)) ∧
    ¬ G.keeps V n p k (zone p k (j-1)) (G.z j) := by
  have step : zone p k j = zone p k (j-1)+1 := by
    cases j with
    | zero => omega
    | succ i => rw [zone,ite_eq_left cut,Nat.succ_sub_one]
  refine ⟨step,?_,?_,?_⟩
  · intro a
    rw [G.marks_endpoint]
    omega
  · intro a
    rw [G.clip_phase V n p k a (G.endpoint j)]
    exact ⟨fun h => ⟨h.2.1.symm,h.2.2⟩,fun h => ⟨hi,h.1.symm,h.2⟩⟩
  · rw [G.clip_phase V n p k _ (G.endpoint j)]
    omega

/-- Singleton restrictions use precisely the old physical zone, including
at the left boundary. At j = n no part of this block owns the event. -/
theorem singleton_phase (n p k a j : Nat) (x : X) :
    G.keeps (fun y => y = G.z j) n p k a x ↔
      x = G.z j ∧ j < n ∧ a = zone p k j := by
  constructor
  · rintro ⟨i,hi,hz,hx,rfl⟩
    obtain rfl := G.owner_unique hx (G.endpoint j)
    exact ⟨rfl,hi,hz.symm⟩
  · rintro ⟨rfl,hj,rfl⟩
    exact ⟨j,hj,rfl,G.endpoint j,rfl⟩

/-- Pulling a clipping predicate to the opened path parameter, separately
in each elementary cell. -/
def pulls (V : X → Prop) (i : Nat) (u : X) :=
  G.Own 0 u ∧ V (G.orbit u i)

theorem clipped_pull (V : X → Prop) (i j : Nat) {u : X} (seed : G.Own 0 u) :
    G.clipped V i (G.orbit u j) ↔ i = j ∧ G.pulls V j u := by
  rw [G.clip_iff V seed, pulls, and_iff_right seed]

/-- Display intervals are [g(a),g(b)) in increasing order and
(g(b),g(a)] in decreasing order. -/
def display {Y : Type} [LT Y] (g : X → Y) (rev : Bool) (V : Y → Prop)
    (i : Nat) (y : Y) : Prop :=
  (if rev then g (G.z (i+1)) < y ∧ ¬ g (G.z i) < y
   else ¬ y < g (G.z i) ∧ y < g (G.z (i+1))) ∧ V y

/-- Only comparisons to the boundaries of cells being displayed are needed.
All zone numbers refer to the old physical order. -/
theorem display_phase {Y : Type} [LT Y] (g : X → Y) (rev : Bool) (V : Y → Prop)
    (n p k a : Nat) {x : X} {i : Nat} (hx : G.Own i x)
    (order : ∀ j, j ≤ n →
      ((if rev then g (G.z j) < g x else g x < g (G.z j)) ↔ x < G.z j)) :
    (∃ l, l < n ∧ zone p k l = a ∧ G.display g rev V l (g x)) ↔
    i < n ∧ zone p k i = a ∧ V (g x) := by
  rw [← G.clip_phase (fun u => V (g u)) n p k a hx]
  have cell (l : Nat) (hl : l < n) :
      G.display g rev V l (g x) ↔ G.clipped (fun u => V (g u)) l x := by
    have left := order l (Nat.le_of_lt hl)
    have right := order (l+1) hl
    cases rev <;> simp only [display,clipped,Own,Bool.false_eq_true,↓reduceIte] at left right ⊢ <;>
      rw [left,right]
    exact and_congr_left' and_comm
  constructor
  · rintro ⟨l,hl,ha,h⟩
    exact ⟨l,hl,ha,(cell l hl).mp h⟩
  · rintro ⟨l,hl,ha,h⟩
    exact ⟨l,hl,ha,(cell l hl).mpr h⟩

/-- The original boundary label is recoverable in either traversal order,
even when the two retained parameter sets use different endpoint rules. -/
theorem inherited_label (U V : X → Prop) {u : X} (seed : G.Own 0 u)
    {i a b : Nat} (x : G.clipped U a (G.orbit u i)) (y : G.clipped V b (G.orbit u (i+1)))
    (p k : Nat) :
    max a b = i+1 ∧ max b a = i+1 ∧
    (zone p k a = zone p k b ↔ (i+1) % p ≠ k) := by
  obtain rfl := ((G.clip_iff U seed _ _).mp x).1
  have eq := ((G.clip_iff V seed _ _).mp y).1
  subst b
  refine ⟨by omega,by omega,?_⟩
  rw [zone_iff (by omega : a ≤ a+1)]
  exact ⟨fun h => h _ (Nat.lt_succ_self _) (Nat.le_refl _),
    fun h j lo hi => by rw [show j = a+1 by omega]; exact h⟩

variable [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

theorem orbit_injective (i : Nat) {x y : X} (e : G.orbit x i = G.orbit y i) : x = y := by
  induction i with
  | zero => exact e
  | succ i ih =>
    apply ih
    rw [orbit,orbit] at e
    rcases Std.lt_trichotomy (G.orbit x i) (G.orbit y i) with lt|same|gt
    · have bad := (G.mono _ _).mpr lt
      rw [e] at bad
      exact False.elim (G.irr _ bad)
    · exact same
    · have bad := (G.mono _ _).mpr gt
      rw [e] at bad
      exact False.elim (G.irr _ bad)

/-- An owned event has one and only one cell/seed address in the path.
The order reflection in Grid implies injectivity on a linear order. -/
theorem pull_unique (onto : ∀ y, ∃ x, G.f x = y) {i : Nat} {e : X} (he : G.Own i e) :
    ∃ u, G.Own 0 u ∧ G.orbit u i = e ∧
      ∀ j v, G.pulls (fun t => t = e) j v ↔ j = i ∧ v = u := by
  obtain ⟨u,hu,eq⟩ := G.seed_exists onto he
  refine ⟨u,hu,eq,?_⟩
  intro j v
  constructor
  · rintro ⟨hv,hit⟩
    have own := G.orbit_own hv j
    rw [hit] at own
    obtain rfl := G.owner_unique own he
    exact ⟨rfl,G.orbit_injective j (hit.trans eq.symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hu,eq⟩

/-- At a boundary the exact seed is z[0], even without global surjectivity. -/
theorem endpoint_pull (i j : Nat) (u : X) :
    G.pulls (fun t => t = G.z j) i u ↔ i = j ∧ u = G.z 0 := by
  constructor
  · rintro ⟨hu,hit⟩
    have own := G.orbit_own hu i
    rw [hit] at own
    obtain rfl := G.owner_unique own (G.endpoint j)
    exact ⟨rfl,G.orbit_injective i (hit.trans (G.orbit_endpoint _).symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨G.endpoint 0,G.orbit_endpoint _⟩

/-- Interior points and non-cut endpoints can mark at most one moving
phase. Two marks force an internal cut, and a third mark is impossible. -/
theorem two_marks {n p k a b : Nat} {e : X}
    (ha : G.marks n p k a e) (hb : G.marks n p k b e) (ne : a ≠ b) :
    ∃ j, 0 < j ∧ j < n ∧ e = G.z j ∧ j % p = k ∧
      ∀ d, G.marks n p k d e ↔ d = a ∨ d = b := by
  have shared {i j : Nat} (l : G.hull i e) (r : G.hull j e) (lt : i < j)
      (diff : zone p k i ≠ zone p k j) : e = G.z j ∧ j % p = k := by
    have last : i+1 = j := by
      by_cases h : i+1 < j
      · have u := G.below_later_mark (G.endpoint (i+1)) h
        exact False.elim (l.2 (Std.lt_of_lt_of_le u (Std.not_lt.mp r.1)))
      · omega
    rw [← last] at r diff ⊢
    have eq := Std.le_antisymm (Std.not_lt.mp l.2) (Std.not_lt.mp r.1)
    refine ⟨eq,?_⟩
    by_cases h : (i+1) % p = k
    · exact h
    · exact False.elim (diff (by rw [zone,ite_eq_right h,Nat.add_zero]))
  have atCut : ∃ j, 0 < j ∧ j < n ∧ e = G.z j ∧ j % p = k := by
    obtain ⟨i,il,ai,l⟩ := ha
    obtain ⟨j,jl,bj,r⟩ := hb
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact ⟨j,by omega,jl,shared l r lt (by omega)⟩
    · subst j; omega
    · exact ⟨i,by omega,il,shared r l gt (by omega)⟩
  obtain ⟨j,hj,jn,rfl,cut⟩ := atCut
  have hit := (G.mark_cut hj jn cut (fun _ => True)).2.1
  refine ⟨j,hj,jn,rfl,cut,?_⟩
  intro d
  rw [hit] at ha hb ⊢
  omega

/-- Both phases touching 4 open under the residue 1 modulo 3. Retaining
only 4 leaves the old cell 4 and old zone 2, even in a reversed display. -/
theorem event_four :
    let A := unitTranslation
    (∀ a, A.marks 6 3 1 a 4 ↔ a = 1 ∨ a = 2) ∧
    (∀ a, A.keeps (fun x => x = 4) 6 3 1 a 4 ↔ a = 2) ∧
    (∀ a, (∃ i, i < 6 ∧ zone 3 1 i = a ∧
      A.display (fun x => -x) true (fun x => x = -4) i (-4)) ↔ a = 2) ∧
    (∀ i u, A.pulls (fun x => x = 4) i u ↔ i = 4 ∧ u = 0) := by
  intro A
  have h := A.mark_cut (n:=6) (p:=3) (k:=1) (j:=4)
    (by decide) (by decide) (by decide) (fun x => x = 4)
  have lo : zone 3 1 (4-1) = 1 := by decide +kernel
  have hi : zone 3 1 4 = 2 := by decide +kernel
  refine ⟨?_,?_,?_,fun i u => A.endpoint_pull i 4 u⟩
  · intro a
    have m := h.2.1 a
    rw [lo,hi] at m
    exact m
  · intro a
    have own := h.2.2.1 a
    rw [hi] at own
    exact own.trans (and_iff_left rfl)
  · intro a
    have d := A.display_phase (fun x => -x) true (fun x => x = -4) 6 3 1 a
      (A.endpoint 4) (by intros; simp)
    rw [hi] at d
    exact d.trans ((and_iff_right (by decide : 4 < 6)).trans (by simp [A,unitTranslation,eq_comm]))

end Grid
end MISR.Walk.Opened
