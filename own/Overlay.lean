module
public import RowLayout
public import Refinement

/-!
# Initial atoms of a pending map

Each of the two tracks pulls back the old end partition in every version.
The index of an atom is the tuple of all its slot choices. Empty intersections
are filtered out. Membership always refers to actual points, including ends.
-/
@[expose] public section
namespace MISR.Walk.Overlay

abbrev Signature (m N : Nat) := Fin m → Bool → Slot N

/-- Either leg of the pending pair can use decreasing coordinates. -/
structure PairMap (D P Y : Type) [LE D] [LE Y] where
  dom : D → Prop
  convex : ConvexI dom
  panel : Bool → P
  port : Bool → Bool
  level : Bool → D → Y
  order : ∀ r, Oriented dom (level r)
  inject : ∀ r x y, dom x → dom y → level r x = level r y → x = y

def PairMap.tip {D P Y : Type} [LE D] [LE Y] (p : PairMap D P Y) (r : Bool) (x : D) :
    Copy P Y := ((p.panel r,p.level r x),p.port r)

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)}

/-- Pending hypotheses at the start of the round. No endpoint assignment
or incident length is supplied. -/
structure Pending (D : Type) [LE D] (m : Nat) (L : Nat → Layer U P Y N mate) where
  pair : PairMap D P Y
  free : ∀ x, pair.dom x → ∀ r, mate (pair.tip r x) = none
  covered : ∀ x, pair.dom x → ∀ r j, j < m → (L j).covered (pair.tip r x).1
  path : ∀ x, pair.dom x → ∀ r j, j < m → (L j).pathOnly (pair.tip r x).1

/-- Deduplication is used only for the finite existence statement. -/
def once {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ once t then once t else a :: once t

private theorem mem_once {α : Type} [DecidableEq α] (a : α) (l : List α) :
    a ∈ once l ↔ a ∈ l := by
  induction l with
  | nil => simp [once]
  | cons b l ih =>
    rw [once]
    split
    · next h =>
      rw [List.mem_cons]
      exact ⟨fun ha => Or.inr (ih.mp ha),fun e => e.elim (fun eq => eq.symm ▸ h) ih.mpr⟩
    · simp [ih]

private theorem nodup_once {α : Type} [DecidableEq α] (l : List α) : (once l).Nodup := by
  induction l with
  | nil => simp [once]
  | cons b l ih =>
    rw [once]
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨h,ih⟩

namespace Pending
variable {L : Nat → Layer U P Y N mate} (H : Pending D m L)

/-- Pull one end interval back to the common pair parameter. -/
def piece (j : Fin m) (r : Bool) (l : Slot N) (x : D) : Prop :=
  H.pair.dom x ∧ (L j.val).terminalAt l (H.pair.tip r x)

def cell (s : Signature m N) (x : D) : Prop :=
  H.pair.dom x ∧ ∀ (j : Fin m) r, (L j.val).terminalAt (s j r) (H.pair.tip r x)

theorem piece_convex (j : Fin m) (r : Bool) (l : Slot N) : ConvexI (H.piece j r l) := by
  have image := ((L j.val).rows l.1).track_convex l.2 (H.pair.panel r) (H.pair.port r)
  have pull := pull_interval H.pair.convex image (H.pair.order r)
  intro x y z a b xy yz
  have h := pull ⟨a.1,a.2.2⟩ ⟨b.1,b.2.2⟩ xy yz
  exact ⟨h.1,a.2.1,h.2⟩

theorem cell_convex (s : Signature m N) : ConvexI (H.cell s) := by
  intro x y z a b xy yz
  exact ⟨H.pair.convex a.1 b.1 xy yz,fun j r =>
    (H.piece_convex j r (s j r) ⟨a.1,a.2 j r⟩ ⟨b.1,b.2 j r⟩ xy yz).2⟩

theorem exists_cell {x : D} (h : H.pair.dom x) : ∃ s, H.cell s x := by
  have ex (j : Fin m) (r : Bool) := (L j.val).terminal_exists
    (H.covered x h r _ j.isLt) (H.path x h r _ j.isLt) (H.free x h r)
  exact ⟨fun j r => Classical.choose (ex j r), h, fun j r => Classical.choose_spec (ex j r)⟩

theorem cell_unique {x : D} {s t : Signature m N} (a : H.cell s x) (b : H.cell t x) :
    s = t := by
  funext j r
  exact (L j.val).terminal_unique (a.2 j r) (b.2 j r)

/-- All and only the nonempty intersections. This specification is
noncomputable on arbitrary intervals. It is not the size estimate. -/
noncomputable def atoms : List (Signature m N) := by
  classical
  let labels : List (Slot N) := (List.finRange N).flatMap fun s => [(s,false),(s,true)]
  exact once ((signatures labels m).filter (fun s => decide (∃ x, H.cell s x)))

theorem atoms_nodup : H.atoms.Nodup := by
  classical
  exact nodup_once _

theorem mem_atoms (s : Signature m N) : s ∈ H.atoms ↔ ∃ x, H.cell s x := by
  classical
  unfold atoms
  dsimp only
  rw [mem_once,List.mem_filter,decide_eq_true_eq,mem_signatures]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro j r
  obtain ⟨a,b⟩ := s j r
  exact List.mem_flatMap.mpr ⟨a,List.mem_finRange a,by cases b <;> simp⟩

theorem covers (x : D) : H.pair.dom x ↔ ∃ s ∈ H.atoms, H.cell s x := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := H.exists_cell h
    exact ⟨s,(H.mem_atoms s).mpr ⟨x,hs⟩,hs⟩
  · rintro ⟨_,_,h⟩
    exact h.1

/-- If a set has the same assigned ends as one point, it stays inside
that point's cell. The converse is maximality of this common refinement. -/
theorem same_cell {x : D} {s : Signature m N} (hx : H.cell s x) (y : D) :
    H.cell s y ↔ H.pair.dom y ∧ ∀ (j : Fin m) r l,
       (L j.val).terminalAt l (H.pair.tip r x) ↔ (L j.val).terminalAt l (H.pair.tip r y) := by
  constructor
  · intro hy
    refine ⟨hy.1,fun j r l => ?_⟩
    constructor
    · intro h
      rw [(L j.val).terminal_unique h (hx.2 j r)]
      exact hy.2 j r
    · intro h
      rw [(L j.val).terminal_unique h (hy.2 j r)]
      exact hx.2 j r
  · exact fun h => ⟨h.1,fun j r => (h.2 j r _).mp (hx.2 j r)⟩

/-- In a fixed version each terminal on this atom has one incident row
and one parameter. The parameter may vary, the row and end slot cannot. -/
theorem incident {s : Signature m N} {x : D} (h : H.cell s x) (j : Fin m) (r : Bool) :
    let a := s j r
    let S := (L j.val).rows a.1
    let t := H.pair.tip r x
    ∃ u, S.dom u ∧ S.tip a.2 u = t ∧
      (∀ k i v, (L j.val).rowAt k i v t.1 → k = a.1 ∧ i = S.lastRow a.2 ∧ v = u) ∧
      (∀ l, (L j.val).terminalAt l t → l = a) := by
  have own := h.2 j r
  obtain ⟨u,hu,eq⟩ := own.2
  refine ⟨u,hu,eq,?_,fun _ hl => (L j.val).terminal_unique hl own⟩
  have a := (L j.val).terminal_row (s:=(s j r).1) (r:=(s j r).2) hu
  rw [eq] at a
  exact fun _ _ _ ht => (L j.val).row_unique ht a

end Pending

def span (s : Signature m N) (r : Bool)
    (j : Fin m) (layers : Nat → Layer U P Y N mate) : Nat :=
  ((layers j.val).rows (s j r).1).d

def MaxOut (M : Matching (Copy P Y)) (off : Word (Copy P Y) → Prop)
    (t : Copy P Y) (d : Nat) : Prop :=
  (∃ w, off w ∧ Follows M t w ∧ w.length = d) ∧
  (∀ v, off v → Follows M t v → v.length ≤ d)

namespace Pending
variable {L : Nat → Layer U P Y N mate} (H : Pending D m L)

theorem maximum {s : Signature m N} {x : D} (h : H.cell s x) (j : Fin m) (r : Bool) :
    MaxOut (matchOf mate) (L j.val).offer (H.pair.tip r x) (span s r j L) :=
  ⟨(L j.val).complete (h.2 j r),(L j.val).outward_bound (h.2 j r)⟩

theorem constant {s : Signature m N} {x y : D} (h : H.cell s x) (g : H.cell s y)
    (j : Fin m) (r : Bool) :
    ∃ d, MaxOut (matchOf mate) (L j.val).offer (H.pair.tip r x) d ∧
         MaxOut (matchOf mate) (L j.val).offer (H.pair.tip r y) d :=
  ⟨_,H.maximum h j r,H.maximum g j r⟩

end Pending
end MISR.Walk.Overlay
