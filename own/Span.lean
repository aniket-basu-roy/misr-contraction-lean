module
public import Geometry

/-!
# Recover the old family from incident lengths

There is no version enumeration in the input. Each version has a fixed
length on the first slot as obtained by overlaying the old path ends.
One witnessed complete traversal at the first mark suffices. Its presence
elsewhere, in either direction, follows from determinism and the lengths.
-/
@[expose] public section
namespace MISR.Walk.Opened

theorem enumerate (m : Nat) (Q : Nat → Prop) :
    ∃ P : Versions m, ∀ i, (∃ k, k < P.size ∧ P.atIdx k = i) ↔ i < m ∧ Q i := by
  suffices ∀ n, n ≤ m → ∃ P : Versions m,
      ∀ i, (∃ k, k < P.size ∧ P.atIdx k = i) ↔ i < n ∧ Q i from this m (Nat.le_refl m)
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨⟨0,id,fun _ _ _ _ h => h,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩, ?_⟩
    simp
  | succ n ih =>
    intro hn
    obtain ⟨P,h⟩ := ih (by omega)
    by_cases q : Q n
    · have out : P.outside n := by
        intro k hk he
        exact Nat.lt_irrefl n ((h n).mp ⟨k,hk,he⟩).1
      refine ⟨P.extend n hn out, ?_⟩
      intro i
      constructor
      · rintro ⟨k,hk,he⟩
        change k < P.size+1 at hk
        cases k with
        | zero =>
          change n = i at he
          subst i
          exact ⟨Nat.lt_succ_self n,q⟩
        | succ k =>
          have e : P.atIdx k = i := by simpa [Versions.extend] using he
          have hi := (h i).mp ⟨k,by omega,e⟩
          exact ⟨by omega,hi.2⟩
      · rintro ⟨hi,qi⟩
        by_cases he : n = i
        · exact ⟨0,Nat.zero_lt_succ _,he⟩
        · obtain ⟨k,hk,e⟩ := (h i).mpr ⟨by omega,qi⟩
          exact ⟨k+1,Nat.succ_lt_succ hk,by simp [Versions.extend,e]⟩
    · refine ⟨P, ?_⟩
      intro i
      rw [h]
      by_cases eq : i = n
      · subst i; simp [q]
      · exact and_congr (by omega) Iff.rfl

/-- Before choosing the long versions. Only the first slot needs an
attained old length table. No hypothesis refers to a new offered word. -/
structure Atlas (X C K : Type) [LT X] (m : Nat) (A : Offers C)
    (M : Matching C) (F : Classifier C) where
  grid : K → Grid X
  width : K → Nat
  positive : ∀ b, 0 < width b
  pin : K → Bool → X → C
  unique : ∀ b b' r r' x y i j, i < width b → j < width b' →
    (grid b).Own i x → (grid b').Own j y →
    pin b r x = pin b' r' y → b = b' ∧ r = r' ∧ x = y
  prim : K → X → Word C
  d : K → Nat
  empty : ∀ j, j < m → A j []
  reverse : ∀ j, j < m → ∀ v, A j v → A j (back v)
  old : ∀ b i x, i < width b → (grid b).Own i x → ∀ r : Bool,
    let t := pin b r x
    let u := if r then back (prim b x) else prim b x
    u.length = d b ∧ hits F u = 0 ∧ Follows M t u ∧
    terminal M t u = pin b (!r) x ∧ M.mate (pin b (!r) x) = none
  seen : ∀ b, ∃ j, j < m ∧ A j (prim b ((grid b).z 0))
  span : K → Nat → Nat
  first : ∀ b i x, i < width b → (grid b).Own i x → ∀ j, j < m →
    let t := pin b false x
    (∃ v, A j v ∧ Follows M t v ∧ v.length = span b j) ∧
    (∀ v, A j v → Follows M t v → v.length ≤ span b j)
  fresh : ∀ b i x, i+1 < width b → (grid b).Own i x →
    let a := pin b true x
    let c := pin b false ((grid b).f x)
    F (a,c) = true ∧ F (c,a) = true

variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C} {F : Classifier C}

namespace Atlas
variable (D : Atlas X C K m A M F)

theorem offered {b : K} {i : Nat} {x : X} (hi : i < D.width b)
    (hx : (D.grid b).Own i x) {j : Nat} (hj : j < m) :
    A j (D.prim b x) ↔ D.span b j = D.d b := by
  obtain ⟨len,_,walk,last,free⟩ := D.old b i x hi hx false
  change (D.prim b x).length = D.d b at len
  change Follows M (D.pin b false x) (D.prim b x) at walk
  rw [← last] at free
  obtain ⟨⟨v,hv,follow,eq⟩,upper⟩ := D.first b i x hi hx j hj
  constructor
  · intro ha
    have e := TerminalTrace.stopped_eq walk follow free (by rw [eq]; exact upper _ ha walk)
    rw [← eq,e,len]
  · intro h
    have e := TerminalTrace.stopped_eq walk follow free (by rw [len,eq,h]; exact Nat.le_refl _)
    rwa [e] at hv

theorem either_end {b : K} {i : Nat} {x : X} (hi : i < D.width b)
    (hx : (D.grid b).Own i x) {j : Nat} (hj : j < m) (r : Bool) :
    A j (if r then back (D.prim b x) else D.prim b x) ↔ D.span b j = D.d b := by
  rw [← D.offered hi hx hj]
  cases r with
  | false => exact Iff.rfl
  | true =>
    exact ⟨fun h => by simpa only [back_back] using D.reverse j hj (back (D.prim b x)) h,
      D.reverse j hj _⟩

noncomputable def family (b : K) : Versions m :=
  Classical.choose (enumerate m (fun i => D.span b i = D.d b))

theorem member (b : K) (j : Nat) :
    (∃ k, k < (D.family b).size ∧ (D.family b).atIdx k = j) ↔
      j < m ∧ D.span b j = D.d b :=
  Classical.choose_spec (enumerate m (fun i => D.span b i = D.d b)) j

theorem nonempty (b : K) : 0 < (D.family b).size := by
  obtain ⟨j,hj,ha⟩ := D.seen b
  have eq := (D.offered (D.positive b) ((D.grid b).endpoint 0) hj).mp ha
  obtain ⟨k,hk,_⟩ := (D.member b j).mpr ⟨hj,eq⟩
  exact Nat.zero_lt_of_lt hk

/-- Permit any explicit residue order on the computed set of long versions. -/
def withOrder (P : K → Versions m)
    (index : ∀ b j, (∃ k, k < (P b).size ∧ (P b).atIdx k = j) ↔
      j < m ∧ D.span b j = D.d b) : System X C K m A M F where
  grid := D.grid
  width := D.width
  pin := D.pin
  unique := D.unique
  prim := D.prim
  d := D.d
  family := P
  omitted := fun _ => 0
  omit_lt := by
    intro b
    obtain ⟨j,hj,ha⟩ := D.seen b
    have eq := (D.offered (D.positive b) ((D.grid b).endpoint 0) hj).mp ha
    obtain ⟨k,hk,_⟩ := (index b j).mpr ⟨hj,eq⟩
    exact Nat.zero_lt_of_lt hk
  empty := D.empty
  fresh := D.fresh
  old := by
    intro b i x hi hx r
    obtain ⟨len,zero,walk,last,free⟩ := D.old b i x hi hx r
    refine ⟨len,zero,walk,last,free,?_,?_⟩
    · intro k hk
      exact (D.either_end hi hx ((P b).valid k hk) r).mpr
        ((index b _).mp ⟨k,hk,rfl⟩).2
    · intro j hj out v hv follow
      apply Nat.lt_of_not_ge
      intro ge
      rw [← last] at free
      have eq := TerminalTrace.stopped_eq walk follow free (by rw [len]; exact ge)
      rw [eq] at hv
      have same := (D.either_end hi hx hj r).mp hv
      obtain ⟨k,hk,h⟩ := (index b j).mpr ⟨hj,same⟩
      exact out k hk h

/-- An enumeration always exists. Omit the version of residue zero. -/
noncomputable def system : System X C K m A M F :=
  D.withOrder D.family D.member

theorem evidence :
    ∀ j, j < m → ∀ v, D.system.offers j v → 2 ≤ hits F v →
      Nonempty (PhaseEvidence m A D.system.offers M F v) :=
  D.system.evidence D.system.covers_self

theorem block {j : Nat} {v : Word C} (hj : j < m)
    (hv : D.system.offers j v) (multi : 2 ≤ hits F v) :
    BlockData m A D.system.offers F v :=
  D.system.block D.system.covers_self hj hv multi

end Atlas
end MISR.Walk.Opened
