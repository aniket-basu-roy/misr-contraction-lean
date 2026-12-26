module

public import Std

/-!
# Common physical walks in synchronized rounds

A word lists the directed links actually traversed, including auxiliary links.
A version offers a word if the traversal is allowed in that version. We count
only a specified subfamily of witnesses. Different versions need not have the
same local descriptions of a word.

The hypotheses on one transfer and one round are explicit below. They concern
the geometry of the construction and do not contain the exponential bound.
The output theorem is `MISR.Walk.Built.invariant`.
-/

@[expose] public section
namespace MISR.Walk

/-! ## Finite families of versions -/

/-- Injectivity on the half-open interval of natural numbers from zero to n. -/
def Distinct (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < n → j < n → f i = f j → i = j

/-- Delete the last image and close the gap in the codomain. -/
theorem count_injection (n p : Nat) (f : Nat → Nat) (hd : Distinct n f)
    (hb : ∀ i, i < n → f i < p) : n ≤ p := by
  induction n generalizing p f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases p with
    | zero =>
      have h := hb n (Nat.lt_succ_self n)
      omega
    | succ p =>
      let g := fun i => if f i < f n then f i else f i - 1
      have neq : ∀ i, i < n → f i ≠ f n := by
        intro i hi he
        have h := hd i n (by omega) (by omega) he
        omega
      have hgd : Distinct n g := by
        intro i j hi hj he
        have hni := neq i hi
        have hnj := neq j hj
        apply hd i j (by omega) (by omega)
        by_cases h₁ : f i < f n <;> by_cases h₂ : f j < f n <;>
          simp [g, h₁, h₂] at he <;> omega
      have hgb : ∀ i, i < n → g i < p := by
        intro i hi
        have hni := neq i hi
        have hbi := hb i (by omega)
        have hbn := hb n (by omega)
        by_cases h : f i < f n <;> simp [g, h] <;> omega
      exact Nat.succ_le_succ (ih p g hgd hgb)

/-- The function outside its indicated initial interval is immaterial. -/
structure Versions (m : Nat) where
  size : Nat
  atIdx : Nat → Nat
  distinct : Distinct size atIdx
  valid : ∀ i, i < size → atIdx i < m

variable {m : Nat} {C : Type}

theorem Versions.size_le (R : Versions m) : R.size ≤ m :=
  count_injection R.size m R.atIdx R.distinct R.valid

def Versions.outside (R : Versions m) (j : Nat) : Prop :=
  ∀ i, i < R.size → R.atIdx i ≠ j

/-- Prepend one additional witness to the enumeration. -/
def Versions.extend (R : Versions m) (j : Nat) (hj : j < m) (h : R.outside j) :
    Versions m where
  size := R.size + 1
  atIdx := fun i => if i = 0 then j else R.atIdx (i - 1)
  distinct := by
    intro i k hi hk he
    cases i with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        have hn := h k (by omega)
        simp at he
        exact False.elim (hn he.symm)
    | succ i =>
      cases k with
      | zero =>
        have hn := h i (by omega)
        simp at he
        exact False.elim (hn he)
      | succ k =>
        simp at he
        exact congrArg Nat.succ (R.distinct i k (by omega) (by omega) he)
  valid := by
    intro i hi
    cases i with
    | zero => exact hj
    | succ i =>
      simpa using R.valid i (by omega)

/-! ## Counting the versions excluded by consecutive boundaries -/

theorem residue_value {p a i : Nat} (ha : a < p) (hi : i < p) :
    (a + i) % p = (if a + i < p then a + i else a + i - p) := by
  by_cases h : a + i < p
  · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h, Nat.mod_eq_sub_mod (show p ≤ a + i by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem distinct_residues {p a i j : Nat} (ha : a < p) (hi : i < p) (hj : j < p)
    (he : (a + i) % p = (a + j) % p) : i = j := by
  rw [residue_value ha hi, residue_value ha hj] at he
  split at he <;> split at he <;> omega

/--
The maximizers P are enumerated by their assigned residues. The physical
boundary numbers start at residue a and form a run of s consecutive residues.
The run is counted in the same order even if traversed backwards. Combining
the witnesses and the excluded residues gives an injection into the p slots.
There is no assumption that s is smaller than p.
-/
theorem phase_gap (R P : Versions m) (a s : Nat) (hr : 0 < R.size)
    (ha : a < P.size)
    (rank : Nat → Nat)
    (loc : ∀ i, i < R.size → rank i < P.size ∧ P.atIdx (rank i) = R.atIdx i)
    (avoid : ∀ i j, i < R.size → j < s → R.atIdx i ≠ P.atIdx ((a+j) % P.size)) :
    R.size + s ≤ P.size := by
  let n := R.size + min s P.size
  let f := fun i => if i < R.size then rank i else (a + (i - R.size)) % P.size
  have hb : ∀ i, i < n → f i < P.size := by
    intro i _
    by_cases h : i < R.size
    · simpa [f,h] using (loc i h).1
    · simp only [f, ite_eq_right h]
      exact Nat.mod_lt _ (by omega)
  have hd : Distinct n f := by
    intro i j hi hj he
    unfold n at hi hj
    by_cases hi' : i < R.size
    · by_cases hj' : j < R.size
      · simp only [f, ite_eq_left hi', ite_eq_left hj'] at he
        apply R.distinct i j hi' hj'
        rw [← (loc i hi').2, ← (loc j hj').2, he]
      · simp only [f, ite_eq_left hi', ite_eq_right hj'] at he
        apply False.elim
        apply avoid i (j - R.size) hi' (by omega)
        rw [← (loc i hi').2, he]
    · by_cases hj' : j < R.size
      · simp only [f, ite_eq_right hi', ite_eq_left hj'] at he
        apply False.elim
        apply avoid j (i - R.size) hj' (by omega)
        rw [← (loc j hj').2, ← he]
      · simp only [f, ite_eq_right hi', ite_eq_right hj'] at he
        have eq := distinct_residues ha (show i - R.size < P.size by omega)
          (show j - R.size < P.size by omega) he
        omega
  have h := count_injection n P.size f hd hb
  unfold n at h
  omega

/-! ## Words, transfer and availability -/

abbrev Word (C : Type) := List (C × C)
abbrev Offers (C : Type) := Nat → Word C → Prop

def Shared (A : Offers C) (R : Versions m) (w : Word C) : Prop :=
  ∀ i, i < R.size → A (R.atIdx i) w

def Invariant (m : Nat) (A : Offers C) : Prop :=
  ∀ (R : Versions m) (w : Word C), 0 < R.size → Shared A R w →
    w.length + 1 ≤ 2 ^ (m - R.size)

/-- A transfer is injective where it is defined. -/
def PartialInjection (T : C → Option C) : Prop :=
  ∀ x y z, T x = some z → T y = some z → x = y

def Carries (T : C → Option C) : Word C → Word C → Prop
  | [], [] => True
  | x :: xs, y :: ys =>
      T x.1 = some y.1 ∧ T x.2 = some y.2 ∧ Carries T xs ys
  | _, _ => False

theorem Carries.unique {T : C → Option C} (ht : PartialInjection T)
    {x y z : Word C} (hx : Carries T x z) (hy : Carries T y z) : x = y := by
  induction z generalizing x y with
  | nil => cases x <;> cases y <;> simp [Carries] at *
  | cons a z ih =>
    cases x with
    | nil => simp [Carries] at hx
    | cons b x =>
      cases y with
      | nil => simp [Carries] at hy
      | cons c y =>
        simp only [Carries] at hx hy
        have he : b = c := Prod.ext (ht _ _ _ hx.1 hy.1) (ht _ _ _ hx.2.1 hy.2.1)
        rw [he, ih hx.2.2 hy.2.2]

theorem Carries.length_eq {T : C → Option C} {x z : Word C}
    (h : Carries T x z) : x.length = z.length := by
  induction x generalizing z with
  | nil => cases z <;> simp [Carries] at *
  | cons b x ih =>
    cases z with
    | nil => simp [Carries] at h
    | cons a z =>
      simp only [Carries] at h
      rw [List.length_cons, List.length_cons, ih h.2.2]

/-- Only intermediate switches matter. There is no preimage condition on
the other copy of either endpoint of the entire walk. -/
def Switches (opp : C → C) : Word C → Prop
  | [] => True
  | [_] => True
  | x :: y :: w => opp x.2 = y.1 ∧ Switches opp (y :: w)

def NoMerge (T : C → Option C) (oldOpp newOpp : C → C) : Prop :=
  ∀ x y a b, T x = some a → T y = some b → newOpp a = b → oldOpp x = y

theorem Carries.switches {T : C → Option C} {oldOpp newOpp : C → C}
    (hn : NoMerge T oldOpp newOpp) {x z : Word C} (h : Carries T x z)
    (hz : Switches newOpp z) : Switches oldOpp x := by
  induction x generalizing z with
  | nil => exact True.intro
  | cons a x ih =>
    cases x with
    | nil => exact True.intro
    | cons b x =>
      cases z with
      | nil => simp [Carries] at h
      | cons c z =>
        cases z with
        | nil => simp [Carries] at h
        | cons d z =>
          change T a.1 = some c.1 ∧ T a.2 = some c.2 ∧
            Carries T (b :: x) (d :: z) at h
          have htail := h.2.2
          simp only [Carries] at htail
          change newOpp c.2 = d.1 ∧ Switches newOpp (d :: z) at hz
          change oldOpp a.2 = b.1 ∧ Switches oldOpp (b :: x)
          exact ⟨hn _ _ _ _ h.2.1 htail.1 hz.1, ih h.2.2 hz.2⟩

/-- This is a per-version hypothesis. There is no prescribed old word. -/
def LocalLift (m : Nat) (T : C → Option C) (A B : Offers C) : Prop :=
  ∀ j, j < m → ∀ w, 0 < w.length → B j w → ∃ u, Carries T u w ∧ A j u

theorem simultaneous_lift {A B : Offers C} {T : C → Option C}
    (ht : PartialInjection T) (hl : LocalLift m T A B)
    (R : Versions m) (w : Word C) (hr : 0 < R.size) (hw : 0 < w.length)
    (hs : Shared B R w) : ∃ u, Carries T u w ∧ u.length = w.length ∧ Shared A R u := by
  obtain ⟨u, hu, _⟩ := hl _ (R.valid 0 hr) w hw (hs 0 hr)
  refine ⟨u, hu, hu.length_eq, ?_⟩
  intro i hi
  obtain ⟨v, hv, hA⟩ := hl _ (R.valid i hi) w hw (hs i hi)
  rw [Carries.unique ht hu hv]
  exact hA

theorem transfer_invariant {A B : Offers C} {T : C → Option C}
    (hA : Invariant m A) (ht : PartialInjection T)
    (hl : LocalLift m T A B) : Invariant m B := by
  intro R w hr hs
  by_cases hw : 0 < w.length
  · obtain ⟨u, _, eq, h⟩ := simultaneous_lift ht hl R w hr hw hs
    rw [← eq]
    exact hA R u hr h
  · have hp : 0 < 2 ^ (m - R.size) := Nat.pow_pos (by decide)
    omega

/-! ## One new step and two possibly different extra witnesses -/

structure Matching (C : Type) where
  opp : C → C
  mate : C → Option C

/-- Start at a terminal, switch copies, and use the available partner. -/
def Follows (M : Matching C) : C → Word C → Prop
  | _, [] => True
  | t, x :: xs =>
      x.1 = M.opp t ∧ M.mate (M.opp t) = some x.2 ∧ Follows M x.2 xs

/-- A longer path, even in a different version, traces the shorter one first. -/
theorem common_prefix {M : Matching C} {t : C} {u v : Word C}
    (hu : Follows M t u) (hv : Follows M t v) (hlen : u.length ≤ v.length) :
    ∃ tail, v = u ++ tail := by
  induction u generalizing t v with
  | nil => exact ⟨v, rfl⟩
  | cons e u ih =>
    cases v with
    | nil => simp at hlen
    | cons f v =>
      simp only [Follows] at hu hv
      have ef : e = f := Prod.ext (hu.1.trans hv.1.symm)
        (Option.some.inj (hu.2.1.symm.trans hv.2.1))
      subst f
      simp only [List.length_cons] at hlen
      obtain ⟨tail, ht⟩ := ih hu.2.2 hv.2.2 (by omega)
      exact ⟨tail, by rw [ht, List.cons_append]⟩

def PrefixClosed (m : Nat) (A : Offers C) : Prop :=
  ∀ j, j < m → ∀ u v, A j (u ++ v) → A j u

def back (w : Word C) : Word C := w.reverse.map Prod.swap

theorem back_length (w : Word C) : (back w).length = w.length := by
  simp [back]

/-- One end has a longest path in a version omitting the new pair.
Only its length and use of the common matching are needed. -/
def Side (A : Offers C) (M : Matching C) (R : Versions m) (t : C) (u : Word C) : Prop :=
  Shared A R u ∧ Follows M t u ∧
    ∃ (j : Nat) (v : Word C), j < m ∧ R.outside j ∧
      A j v ∧ Follows M t v ∧ u.length ≤ v.length

theorem side_bound {A : Offers C} (hi : Invariant m A) (hc : PrefixClosed m A)
    {R : Versions m} {t : C} {M : Matching C} {u : Word C} (h : Side A M R t u) :
    R.size + 1 ≤ m ∧ u.length + 1 ≤ 2 ^ (m - (R.size + 1)) := by
  obtain ⟨hr, hu, j, v, hj, hout, hv, hf, hl⟩ := h
  obtain ⟨tail, htail⟩ := common_prefix hu hf hl
  rw [htail] at hv
  let S := R.extend j hj hout
  have hs : Shared A S u := by
    intro i hidx
    change i < R.size + 1 at hidx
    cases i with
    | zero => exact hc j hj u tail hv
    | succ i =>
      change A (if i.succ = 0 then j else R.atIdx (i.succ - 1)) u
      simpa using hr i (by omega)
  exact ⟨S.size_le, hi S u (Nat.zero_lt_succ _) hs⟩

theorem join_bound {A : Offers C} (hi : Invariant m A) (hc : PrefixClosed m A)
    {R : Versions m} {M : Matching C} {u v : Word C} {e : C × C}
    (hu : Side A M R e.1 u) (hv : Side A M R e.2 v) :
    (back u ++ e :: v).length + 1 ≤ 2 ^ (m - R.size) := by
  obtain ⟨hr, hu'⟩ := side_bound hi hc hu
  have hv' := (side_bound hi hc hv).2
  have hsub : m - R.size = (m - (R.size + 1)) + 1 := by omega
  rw [List.length_append, back_length, List.length_cons, hsub, Nat.pow_succ]
  omega

/-! ## A walk making several returns -/

/-- Split at the s traversals of the new closing relation. A fragment has at
most d links, including the possibly incomplete first and last fragments. -/
inductive Pieces (d : Nat) : Nat → Word C → Prop where
  | last (u : Word C) (hu : u.length ≤ d) : Pieces d 0 u
  | more (u : Word C) (e : C × C) {s : Nat} {v : Word C}
      (hu : u.length ≤ d) (rest : Pieces d s v) :
      Pieces d (s+1) (u ++ e :: v)

theorem Pieces.bound {d s : Nat} {w : Word C} (h : Pieces d s w) :
    w.length + 1 ≤ (s+1) * (d+1) := by
  induction h with
  | last u hu => simpa using Nat.succ_le_succ hu
  | more u e hu _ ih =>
    rw [List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem succ_le_two_pow (s : Nat) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => exact Nat.le_refl 1
  | succ s ih =>
    rw [Nat.pow_succ]
    omega

/-- A common complete traversal between two returns identifies the
maximizing versions. Each of those versions has one assigned residue.
An offered walk cannot cross a boundary of that version's residue. -/
def Circuit (A B : Offers C) (R : Versions m) (w : Word C) : Prop :=
  ∃ (base : Word C) (P : Versions m) (a s : Nat),
    2 ≤ s ∧ a < P.size ∧ Pieces base.length s w ∧
    Shared A P base ∧ Shared A R base ∧
    (∀ j, j < m → A j base → ∃ k, k < P.size ∧ P.atIdx k = j) ∧
    (∀ j, j < s → ¬ B (P.atIdx ((a+j) % P.size)) w)

theorem circuit_bound {A B : Offers C} (hi : Invariant m A)
    {R : Versions m} {w : Word C} (hr : 0 < R.size) (hs : Shared B R w)
    (h : Circuit A B R w) : w.length + 1 ≤ 2 ^ (m - R.size) := by
  obtain ⟨base, P, a, s, _, ha, hc, hp, hb, hmax, hcut⟩ := h
  have locate : ∀ i, ∃ k, i < R.size → k < P.size ∧ P.atIdx k = R.atIdx i := by
    intro i
    by_cases h : i < R.size
    · obtain ⟨k, hk⟩ := hmax _ (R.valid i h) (hb i h)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun hi => False.elim (h hi)⟩
  let rank := fun i => Classical.choose (locate i)
  have loc : ∀ i, i < R.size → rank i < P.size ∧ P.atIdx (rank i) = R.atIdx i :=
    fun i => Classical.choose_spec (locate i)
  have avoid : ∀ i j, i < R.size → j < s → R.atIdx i ≠ P.atIdx ((a+j) % P.size) := by
    intro i j hi' hj he
    apply hcut j hj
    rw [← he]
    exact hs i hi'
  have gap := phase_gap R P a s hr ha rank loc avoid
  have pp := P.size_le
  have old := hi P base (by omega) hp
  calc
    w.length + 1 ≤ (s+1) * (base.length + 1) := hc.bound
    _ ≤ 2 ^ s * (base.length + 1) := Nat.mul_le_mul_right _ (succ_le_two_pow s)
    _ ≤ 2 ^ s * 2 ^ (m - P.size) := Nat.mul_le_mul_left _ old
    _ = 2 ^ (s + (m - P.size)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ (m - R.size) := Nat.pow_le_pow_right (by decide) (by omega)

/-! ## Histories and the invariant -/

/-- Geometric interface for a synchronized round. A newly available word
has a decomposition common to all its witnesses. -/
def Round (m : Nat) (A B : Offers C) : Prop :=
  PrefixClosed m A ∧
    ∀ (R : Versions m) (w : Word C), 0 < R.size → Shared B R w →
      Shared A R w ∨
      (∃ (M : Matching C) (e : C × C) (u v : Word C),
        w = back u ++ e :: v ∧ Side A M R e.1 u ∧ Side A M R e.2 v) ∨
      Circuit A B R w

theorem round_invariant {A B : Offers C} (hi : Invariant m A) (h : Round m A B) :
    Invariant m B := by
  intro R w hr hs
  rcases h.2 R w hr hs with hold | hjoin | hcycle
  · exact hi R w hr hold
  · obtain ⟨_, _, _, _, rfl, hu, hv⟩ := hjoin
    exact join_bound hi h.1 hu hv
  · exact circuit_bound hi hr hs hcycle

/-- Any finite interleaving of transfers and rounds, with copy labels taken
from a common alphabet (for example, the disjoint union of the scales). -/
inductive Built (m : Nat) (C : Type) : Offers C → Prop where
  | init : Built m C (fun _ w => w = [])
  | transfer {A B : Offers C} {T : C → Option C} (old : Built m C A)
      (inj : PartialInjection T) (lift : LocalLift m T A B) : Built m C B
  | round {A B : Offers C} (old : Built m C A) (step : Round m A B) : Built m C B

theorem Built.invariant {A : Offers C} (h : Built m C A) : Invariant m A := by
  induction h with
  | init =>
    intro R w hr hw
    have empty : w = [] := hw 0 hr
    rw [empty, List.length_nil]
    exact Nat.pow_pos (by decide)
  | transfer _ inj lift ih => exact transfer_invariant ih inj lift
  | round _ step ih => exact round_invariant ih step

/-- The number of primitive row visits in any one offered traversal. -/
theorem row_bound {A : Offers C} (h : Built m C A) {j : Nat} (hj : j < m)
    {w : Word C} (hw : A j w) : w.length + 1 ≤ 2 ^ (m-1) := by
  let R : Versions m := ⟨1, fun _ => j, by intro i k hi hk _; omega, fun _ _ => hj⟩
  exact h.invariant R w (Nat.zero_lt_succ 0) (fun _ _ => hw)


/-! ## Deriving the round interface from local statements

This part allows the geometric argument to work with the old matching,
a global classifier of fresh steps, and assertions about individual
traversals. No rule below takes a proposed set of simultaneous witnesses
as an input. -/

/-- The free slot reached after walking from t. -/
def terminal (M : Matching C) : C → Word C → C
  | t, [] => M.opp t
  | _, x :: w => terminal M x.2 w

/-- Any two paths from the same pending slot reaching a pending slot
coincide, even when one has zero steps. Pending slots have no old mate. -/
theorem common_neighbor {M : Matching C} {t : C} {u v : Word C}
    (hu : Follows M t u) (hv : Follows M t v)
    (fu : M.mate (terminal M t u) = none)
    (fv : M.mate (terminal M t v) = none) : u = v := by
  induction u generalizing t v with
  | nil =>
    cases v with
    | nil => rfl
    | cons e v =>
      simp only [terminal] at fu
      simp only [Follows, fu] at hv
      simp at hv
  | cons e u ih =>
    cases v with
    | nil =>
      simp only [terminal] at fv
      simp only [Follows, fv] at hu
      simp at hu
    | cons f v =>
      simp only [Follows] at hu hv
      have ef : e = f := Prod.ext (hu.1.trans hv.1.symm)
        (Option.some.inj (hu.2.1.symm.trans hv.2.1))
      subst f
      simp only [terminal] at fu fv
      rw [ih hu.2.2 hv.2.2 fu fv]

abbrev Classifier (C : Type) := C × C → Bool

/-- Count occurrences, including repeated traversals and auxiliary links. -/
def hits (F : Classifier C) : Word C → Nat
  | [] => 0
  | e :: w => (if F e then 1 else 0) + hits F w

theorem first_hit {F : Classifier C} {w : Word C} (h : 0 < hits F w) :
    ∃ (x : Word C) (e : C × C) (y : Word C),
      w = x ++ e :: y ∧ hits F x = 0 ∧ F e = true ∧ hits F w = hits F y + 1 := by
  induction w with
  | nil => simp [hits] at h
  | cons e w ih =>
    by_cases he : F e = true
    · exact ⟨[], e, w, rfl, rfl, he, by simp [hits, he, Nat.add_comm]⟩
    · have hp : 0 < hits F w := by simpa [hits, he] using h
      obtain ⟨x, f, y, eq, hx, hf, hc⟩ := ih hp
      exact ⟨e :: x, f, y, by rw [eq, List.cons_append], by simp [hits, he, hx],
        hf, by simpa [hits, he] using hc⟩

/-- No surviving fragment of a broken list links two eligible slots.
The classifier here labels return steps. -/
theorem one_return_of_uniform_break {F : Classifier C} {w : Word C}
    (h : ∀ (x : Word C) (e : C × C) (y : Word C) (f : C × C) (z : Word C),
      w = x ++ e :: (y ++ f :: z) → F e = true → hits F y = 0 → F f = true → False) :
    hits F w ≤ 1 := by
  by_cases hh : 1 < hits F w
  · obtain ⟨x, e, rest, eq, _, he, hs⟩ := first_hit (show 0 < hits F w by omega)
    obtain ⟨y, f, z, eq', hy, hf, _⟩ := first_hit (show 0 < hits F rest by omega)
    rw [eq'] at eq
    exact False.elim (h x e y f z eq he hy hf)
  · omega

/-- A purely local bound on any consecutive segment of old links. -/
def GapBound (F : Classifier C) (d : Nat) (w : Word C) : Prop :=
  ∀ x y z, w = x ++ (y ++ z) → hits F y = 0 → y.length ≤ d

theorem pieces_of_gaps {F : Classifier C} {d : Nat} {w : Word C} (h : GapBound F d w) :
    Pieces d (hits F w) w := by
  suffices ∀ n, ∀ v : Word C, hits F v = n → GapBound F d v → Pieces d n v from
    this _ w rfl h
  intro n
  induction n with
  | zero =>
    intro v hv hg
    exact Pieces.last v (hg [] v [] (by simp) hv)
  | succ n ih =>
    intro v hv hg
    obtain ⟨x, e, rest, eq, hx, _, hs⟩ := first_hit (show 0 < hits F v by omega)
    have left := hg [] x (e :: rest) eq hx
    have right : GapBound F d rest := by
      intro a b c he hb
      apply hg (x ++ e :: a) b c _ hb
      rw [eq, he, List.append_assoc, List.cons_append]
    rw [eq]
    exact Pieces.more x e left (ih rest (by omega) right)

theorem back_back (w : Word C) : back (back w) = w := by
  simp [back, List.map_reverse, List.map_map, Function.comp_def]

/-- A version with a longest path at the given slot omits every use of e.
The statement applies separately at the two terminals. -/
def Omission (m : Nat) (A B : Offers C) (M : Matching C) (e : C × C) (t : C) : Prop :=
  ∃ (j : Nat) (u : Word C), j < m ∧ A j u ∧ Follows M t u ∧
    (∀ x y, ¬ B j (x ++ e :: y)) ∧
    (∀ i, i < m → ∀ v, A i v → Follows M t v → v.length ≤ u.length)

theorem Omission.side {A B : Offers C} {M : Matching C} {R : Versions m}
    {x y v : Word C} {e : C × C} {t : C} (h : Omission m A B M e t)
    (hr : 0 < R.size) (hb : Shared B R (x ++ e :: y))
    (ha : Shared A R v) (hf : Follows M t v) : Side A M R t v := by
  obtain ⟨j, u, hj, hu, follow, dropped, longest⟩ := h
  refine ⟨ha, hf, j, u, hj, ?_, hu, follow,
    longest _ (R.valid 0 hr) v (ha 0 hr) hf⟩
  intro i hi he
  apply dropped x y
  rw [← he]
  exact hb i hi

/-- In a multi-return traversal, phase cuts are tested at the physical
boundary numbers lo through lo + s - 1, independent of orientation. The
old complete traversal between the first two returns determines P. -/
def BlockData (m : Nat) (A B : Offers C) (F : Classifier C) (w : Word C) : Prop :=
  ∃ (base : Word C) (P : Versions m) (lo : Nat), 0 < P.size ∧
    GapBound F base.length w ∧ Shared A P base ∧
    (∀ i, i < m → B i w → A i base) ∧
    (∀ i, i < m → A i base → ∃ k, k < P.size ∧ P.atIdx k = i) ∧
    (∀ k, k < P.size → B (P.atIdx k) w →
      ∀ b, lo ≤ b → b < lo + hits F w → b % P.size ≠ k)

theorem BlockData.circuit {A B : Offers C} {F : Classifier C} {w : Word C}
    {R : Versions m} (h : BlockData m A B F w) (hs : Shared B R w)
    (hn : 2 ≤ hits F w) : Circuit A B R w := by
  obtain ⟨base, P, lo, hp, hg, old, between, loc, noCut⟩ := h
  refine ⟨base, P, lo % P.size, hits F w, hn, Nat.mod_lt _ hp, pieces_of_gaps hg,
    old, fun i hi => between _ (R.valid i hi) (hs i hi), loc, ?_⟩
  intro j hj hw
  apply noCut _ (Nat.mod_lt _ hp) hw (lo + j) (by omega) (by omega)
  rw [Nat.mod_add_mod]

/--
The interface to the geometric argument. A single physical classifier F
is shared across the versions. The old matching and omission policies are
also chosen for the whole round. The three cases are stated witness by
witness, without referring to the walk invariant.
-/
structure LocalRound (m : Nat) (A B : Offers C) where
  F : Classifier C
  M : Matching C
  closed : PrefixClosed m A
  unchanged : ∀ j, j < m → ∀ w, B j w → hits F w = 0 → A j w
  omitLeft : ∀ e, F e = true → Omission m A B M e e.1
  omitRight : ∀ e, F e = true → Omission m A B M e e.2
  split : ∀ j, j < m → ∀ x e y, B j (x ++ e :: y) →
    hits F x = 0 → F e = true → hits F y = 0 →
      A j (back x) ∧ Follows M e.1 (back x) ∧ A j y ∧ Follows M e.2 y
  block : ∀ j, j < m → ∀ w, B j w → 2 ≤ hits F w → BlockData m A B F w

theorem LocalRound.round {A B : Offers C} (h : LocalRound m A B) : Round m A B := by
  refine ⟨h.closed, ?_⟩
  intro R w hr hs
  by_cases h0 : hits h.F w = 0
  · exact Or.inl (fun i hi => h.unchanged _ (R.valid i hi) w (hs i hi) h0)
  right
  by_cases h2 : 2 ≤ hits h.F w
  · exact Or.inr ((h.block _ (R.valid 0 hr) w (hs 0 hr) h2).circuit hs h2)
  left
  obtain ⟨x, e, y, eq, hx, he, count⟩ := first_hit (show 0 < hits h.F w by omega)
  have hy : hits h.F y = 0 := by omega
  rw [eq] at hs
  have splitAt := fun i hi => h.split _ (R.valid i hi) x e y (hs i hi) hx he hy
  have pivot := splitAt 0 hr
  exact ⟨h.M, e, back x, y, by rw [back_back, eq],
    (h.omitLeft e he).side hr hs (fun i hi => (splitAt i hi).1) pivot.2.1,
    (h.omitRight e he).side hr hs (fun i hi => (splitAt i hi).2.2.1) pivot.2.2.2⟩

theorem Built.localRound {A B : Offers C} (prev : Built m C A)
    (h : LocalRound m A B) : Built m C B :=
  Built.round prev h.round

end MISR.Walk
