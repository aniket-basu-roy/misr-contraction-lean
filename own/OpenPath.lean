module
public import Grid
public import Gaps

/-!
# Opened moving phases

K identifies a common moving block before the extra phase cuts. The two
terminal slots are indexed by false (entry in increasing order) and true
(exit in increasing order). Exchange the slots if the map moving to the
right is the inverse of the original return. The primitive word can be empty.
-/
@[expose] public section
namespace MISR.Walk.Opened
open Phase

def zone (p k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => zone p k j + (if (j+1) % p = k then 1 else 0)

theorem zone_mono {a b : Nat} (p k : Nat) (ab : a ≤ b) : zone p k a ≤ zone p k b := by
  induction b with
  | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by rw [zone]; omega)

theorem no_internal_cut {p k a b : Nat} (same : zone p k a = zone p k b)
    (n : Nat) (ha : a < n) (hb : n ≤ b) : n % p ≠ k := by
  cases n with
  | zero => omega
  | succ n =>
    intro cut
    have left := zone_mono p k (show a ≤ n by omega)
    have right := zone_mono p k hb
    rw [zone, ite_eq_left cut] at right
    omega

/-- Inputs at old slots. Uniqueness is required only on owned cells.
No walk decomposition, phase trace, or labels are inputs. -/
structure System (X C K : Type) [LT X] (m : Nat) (A : Offers C)
    (M : Matching C) (F : Classifier C) where
  grid : K → Grid X
  width : K → Nat
  pin : K → Bool → X → C
  unique : ∀ b b' r r' x y i j, i < width b → j < width b' →
    (grid b).Own i x → (grid b').Own j y →
    pin b r x = pin b' r' y → b = b' ∧ r = r' ∧ x = y
  prim : K → X → Word C
  d : K → Nat
  family : K → Versions m
  omitted : K → Nat
  omit_lt : ∀ b, omitted b < (family b).size
  empty : ∀ j, j < m → A j []
  /-- Full old paths in the long versions and strict truncation elsewhere. -/
  old : ∀ b i x, i < width b → (grid b).Own i x → ∀ r : Bool,
    let t := pin b r x
    let u := if r then back (prim b x) else prim b x
    u.length = d b ∧ hits F u = 0 ∧ Follows M t u ∧
    terminal M t u = pin b (!r) x ∧ M.mate (pin b (!r) x) = none ∧
    (∀ k, k < (family b).size → A ((family b).atIdx k) u) ∧
    (∀ j, j < m → (family b).outside j → ∀ v, A j v → Follows M t v → v.length < d b)
  /-- Physical returns of this block are fresh in the origin round.
  Only blocks supporting multiple returns need be represented. -/
  fresh : ∀ b i x, i+1 < width b → (grid b).Own i x →
    let a := pin b true x
    let c := pin b false ((grid b).f x)
    F (a,c) = true ∧ F (c,a) = true

variable {X C K : Type} [LT X] {m : Nat} {A B : Offers C} {M : Matching C}
    {F : Classifier C} {w : Word C} {S : System X C K m A M F}

namespace System
variable (S : System X C K m A M F)

def At (v : C) (i : Nat) : Prop :=
  ∃ b r x, i < S.width b ∧ (S.grid b).Own i x ∧ S.pin b r x = v

noncomputable def owner (v : C) : Nat := by
  classical
  exact if h : ∃ i, S.At v i then Classical.choose h else 0

theorem owner_pin {b : K} {x : X} {i : Nat} (r : Bool) (hi : i < S.width b)
    (hx : (S.grid b).Own i x) : S.owner (S.pin b r x) = i := by
  have ex : ∃ j, S.At (S.pin b r x) j := ⟨i,b,r,x,hi,hx,rfl⟩
  rw [owner, dite_eq_left ex]
  obtain ⟨b',r',y,hj,hy,he⟩ := Classical.choose_spec ex
  obtain ⟨rfl,_,rfl⟩ := S.unique _ _ _ _ _ _ _ _ hj hi hy hx he
  exact (S.grid _).owner_unique hy hx

noncomputable def label (e : C × C) : Nat := max (S.owner e.1) (S.owner e.2)

end System

/-- Align the orbit with cell zero even if the phase starts later. -/
structure Run (S : System X C K m A M F) where
  b : K
  x : X
  seed : (S.grid b).Own 0 x
  lo : Nat
  hi : Nat
  order : lo ≤ hi
  stop : hi < S.width b
  rev : Bool

namespace Run
variable (R : Run S)

def n := R.hi - R.lo
def cell (j : Nat) := if R.rev then R.hi - j else R.lo + j
def point (j : Nat) := (S.grid R.b).orbit R.x (R.cell j)
def entry (j : Nat) := S.pin R.b R.rev (R.point j)
def exit (j : Nat) := S.pin R.b (!R.rev) (R.point j)
def part (j : Nat) := if R.rev then back (S.prim R.b (R.point j)) else S.prim R.b (R.point j)
def jump (j : Nat) := (R.exit j, R.entry (j+1))
def path := chain R.part R.jump 0 R.n
def contains (w : Word C) := ∃ x y, R.path = x ++ (w ++ y)

/-- Compute phase numbers at the extreme cells. No walk labels are tested. -/
def permits (i : Nat) : Prop :=
  ∃ k, k < (S.family R.b).size ∧ (S.family R.b).atIdx k = i ∧ k ≠ S.omitted R.b ∧
    zone (S.family R.b).size k R.lo = zone (S.family R.b).size k R.hi

theorem bounds {j : Nat} (h : j ≤ R.n) : R.lo ≤ R.cell j ∧ R.cell j ≤ R.hi := by
  have := R.order
  unfold n at h
  unfold cell
  split <;> omega

theorem valid {j : Nat} (h : j ≤ R.n) : R.cell j < S.width R.b :=
  Nat.lt_of_le_of_lt (R.bounds h).2 R.stop

theorem owned (j : Nat) : (S.grid R.b).Own (R.cell j) (R.point j) :=
  (S.grid R.b).orbit_own R.seed _

theorem data (j : Nat) (h : j ≤ R.n) :
    (R.part j).length = S.d R.b ∧ hits F (R.part j) = 0 ∧
    Follows M (R.entry j) (R.part j) ∧ terminal M (R.entry j) (R.part j) = R.exit j ∧
    M.mate (R.exit j) = none ∧
    (∀ k, k < (S.family R.b).size → A ((S.family R.b).atIdx k) (R.part j)) ∧
    (∀ i, i < m → (S.family R.b).outside i → ∀ v, A i v →
      Follows M (R.entry j) v → v.length < S.d R.b) :=
  S.old R.b _ _ (R.valid h) (R.owned j) R.rev

theorem flagged (j : Nat) (h : j < R.n) : F (R.jump j) = true := by
  have hj := R.valid (Nat.le_of_lt h)
  have hj' := R.valid (Nat.succ_le_of_lt h)
  cases r : R.rev with
  | false =>
    have eq : R.cell (j+1) = R.cell j + 1 := by simp [cell,r,Nat.add_assoc]
    have pt : R.point (j+1) = (S.grid R.b).f (R.point j) := by
      unfold point
      rw [eq, Grid.orbit]
    rw [eq] at hj'
    simpa only [jump,exit,entry,r,Bool.not_false,pt] using
      (S.fresh _ _ _ hj' (R.owned j)).1
  | true =>
    have eq : R.cell j = R.cell (j+1) + 1 := by
      unfold n at h
      simp only [cell,r,ite_true]
      omega
    have pt : R.point j = (S.grid R.b).f (R.point (j+1)) := by
      unfold point
      rw [eq, Grid.orbit]
    rw [eq] at hj
    simpa only [jump,exit,entry,r,Bool.not_true,pt] using
      (S.fresh _ _ _ hj (R.owned (j+1))).2

theorem jump_label (j : Nat) (h : j < R.n) :
    S.label (R.jump j) = max (R.cell j) (R.cell (j+1)) := by
  unfold System.label jump entry exit
  dsimp only
  rw [S.owner_pin _ (R.valid (j:=j) (by omega)) (R.owned j),
    S.owner_pin _ (R.valid (j:=j+1) (by omega)) (R.owned (j+1))]

theorem steps {i s : Nat} (lim : i+s ≤ R.n) :
    Steps s (fun j => R.cell (i+j)) := by
  unfold n at lim
  constructor
  · intro j hj
    cases r : R.rev <;> simp [cell,r] <;> omega
  · intro j hj
    cases r : R.rev <;> simp [cell,r] <;> omega

theorem in_bounds (j : Nat) (h : j < R.n) :
    R.lo < S.label (R.jump j) ∧ S.label (R.jump j) ≤ R.hi := by
  rw [R.jump_label j h]
  have h0 := R.bounds (Nat.le_of_lt h)
  have h1 := R.bounds (j:=j+1) (by omega)
  have diff := (R.steps (i := 0) (s := R.n) (by omega)).one j h
  simp only [Nat.zero_add] at diff
  omega

theorem extract (sub : R.contains w) (multi : 2 ≤ hits F w) :
    ∃ i, i + hits F w ≤ R.n ∧
      (∀ j, (h : j < (w.filter F).length) → (w.filter F)[j] = R.jump (i+j)) ∧
      ∃ x y, w = x ++ (R.part (i+1) ++ y) :=
  chain_extract (fun j h => (R.data j h).2.1) R.flagged sub multi

theorem gaps (sub : R.contains w) : GapBound F (S.d R.b) w :=
  chain_gaps (fun j h => (R.data j h).1) R.flagged sub

theorem trace {i : Nat} (lim : i + hits F w ≤ R.n)
    (read : ∀ j, (h : j < (w.filter F).length) → (w.filter F)[j] = R.jump (i+j)) :
    BoundaryTrace F w S.label (fun j => R.cell (i+j)) := by
  refine ⟨R.steps lim, ?_⟩
  intro j hj
  have h := hj
  rw [filter_hits] at h
  rw [read j hj, R.jump_label (i+j) (by omega), Nat.add_assoc]

theorem all_labels (sub : R.contains w) (multi : 2 ≤ hits F w) :
    ∀ e ∈ w, F e = true → R.lo < S.label e ∧ S.label e ≤ R.hi := by
  obtain ⟨i,lim,read,_⟩ := R.extract sub multi
  intro e he hf
  have mem : e ∈ w.filter F := List.mem_filter.mpr ⟨he,hf⟩
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
  rw [read j hj]
  rw [filter_hits] at hj
  exact R.in_bounds _ (by omega)

/-- A shared physical word cannot come from two different moving blocks. -/
theorem same_block (Q : Run S) (hw : R.contains w) (hq : Q.contains w)
    (multi : 2 ≤ hits F w) : R.b = Q.b := by
  obtain ⟨i,lim,ri,_⟩ := R.extract hw multi
  obtain ⟨j,lim',rj,_⟩ := Q.extract hq multi
  have hl : 0 < (w.filter F).length := by rw [filter_hits]; omega
  have e : R.jump i = Q.jump j := by simpa using (ri 0 hl).symm.trans (rj 0 hl)
  exact (S.unique _ _ _ _ _ _ _ _ (R.valid (j:=i) (by omega))
    (Q.valid (j:=j) (by omega)) (R.owned _) (Q.owned _) (congrArg Prod.fst e)).1

end Run
end MISR.Walk.Opened
