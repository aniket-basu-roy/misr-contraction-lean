module
public import ClockChecks
public import ImprovedRetention
@[expose] public section

/-! A phase cut can be seen on many scales. A loss is charged to an input
segment in the original version order. No local event count is assumed. -/
namespace MISR.Integration.Destination.Native
open MISR.Walk MISR.Cost

/-- Entries are (segment, scale, version). Repetitions are allowed, including
repeated entries at one scale. The boundary is numbered in the birth grid. -/
structure CutLog (M : ℕ) (ι : Type*) where
  events : List (ι × ℕ × ℕ)
  family : ι → Versions M
  label : ι → ℕ
  paid : ∀ x t v, (x,t,v) ∈ events →
    0 < (family x).size ∧ (family x).atIdx (label x % (family x).size) = v

namespace CutLog
variable {M : ℕ} {ι : Type*}

/-- The local certificate needed by a log entry follows from the native
one-jump permission test. It uses the original rank, even if the surviving
versions have since changed. -/
theorem birth_charge {X C B : Type} [LT X] {A : Offers C} {N : Matching C}
    {F : Classifier C} {S : Opened.System X C B M A N F} (Q : Opened.Run S)
    (one : Q.n = 1) {j : ℕ} (rank : j < (S.family Q.b).size)
    (active : j ≠ S.omitted Q.b) (denied : ¬ Q.permits ((S.family Q.b).atIdx j)) :
    0 < (S.family Q.b).size ∧
    (S.family Q.b).atIdx ((Q.lo+1) % (S.family Q.b).size) = (S.family Q.b).atIdx j :=
  ⟨Nat.zero_lt_of_lt rank,congrArg (S.family Q.b).atIdx ((Q.cut_one one rank active).mp denied)⟩

/-- The run and its orientation may differ between sightings. Only the
birth family and physical boundary label must agree. The native block
type, matching, and classifier can all depend on the input segment. -/
def ofRuns {X C : Type} [LT X] {B : ι → Type}
    {A : ι → Offers C} {N : ι → Matching C} {F : ι → Classifier C}
    (S : ∀ x, Opened.System X C (B x) M (A x) (N x) (F x))
    (events : List (ι × ℕ × ℕ)) (family : ι → Versions M) (label : ι → ℕ)
    (trace : ∀ x t v, (x,t,v) ∈ events →
      ∃ Q : Opened.Run (S x), Q.n = 1 ∧ (S x).family Q.b = family x ∧
        Q.lo+1 = label x ∧ ∃ j, j < ((S x).family Q.b).size ∧
          j ≠ (S x).omitted Q.b ∧ ((S x).family Q.b).atIdx j = v ∧ ¬ Q.permits v) :
    CutLog M ι where
  events := events
  family := family
  label := label
  paid := by
    intro x t v ev
    obtain ⟨Q,one,same,number,j,rank,active,rfl,denied⟩ := trace x t v ev
    rw [← same,← number]
    exact birth_charge Q one rank active denied

variable (E : CutLog M ι) (U : Finset ι)

theorem unique_version {x : ι} {t t' v v' : ℕ}
    (first : (x,t,v) ∈ E.events) (later : (x,t',v') ∈ E.events) : v = v' :=
  (E.paid x t v first).2.symm.trans (E.paid x t' v' later).2

theorem valid_version {x : ι} {t v : ℕ} (event : (x,t,v) ∈ E.events) : v < M := by
  obtain ⟨pos,eq⟩ := E.paid x t v event
  rw [← eq]
  exact (E.family x).valid _ (Nat.mod_lt _ pos)

/-- The first appearance of a charge suffices. Outside IDs cannot consume
budget from the current input. -/
noncomputable def lost (v : ℕ) : Finset ι := by
  classical
  exact U.filter (fun x => ∃ t, (x,t,v) ∈ E.events)

theorem mem_lost {x : ι} {v : ℕ} :
    x ∈ E.lost U v ↔ x ∈ U ∧ ∃ t, (x,t,v) ∈ E.events := by
  classical
  simp only [lost, Finset.mem_filter]

theorem disjoint {v w : ℕ} (ne : v ≠ w) : Disjoint (E.lost U v) (E.lost U w) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,a⟩ := ((E.mem_lost U).mp hx).2
  obtain ⟨_,b⟩ := ((E.mem_lost U).mp hy).2
  exact ne (E.unique_version a b)

noncomputable def seen (h : ℕ) : Finset ι := by
  classical
  exact U.filter (fun x => ∃ v < h, ∃ t, (x,t,v) ∈ E.events)

theorem mem_seen {x : ι} {h : ℕ} :
    x ∈ E.seen U h ↔ x ∈ U ∧ ∃ v < h, ∃ t, (x,t,v) ∈ E.events := by
  classical
  simp only [seen, Finset.mem_filter]

/-- Exact telescoping identity across the prefix of versions. -/
theorem seen_card (h : ℕ) :
    sumLt (fun v => (E.lost U v).card) h = (E.seen U h).card := by
  classical
  induction h with
  | zero =>
    have nil : E.seen U 0 = ∅ := by ext x; simp [mem_seen]
    rw [nil,sumLt,Finset.card_empty]
  | succ h ih =>
    have sep : Disjoint (E.seen U h) (E.lost U h) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨inU,v,hv,event⟩ := (E.mem_seen U).mp hx
      exact Finset.disjoint_left.mp (E.disjoint U (Nat.ne_of_lt hv))
        ((E.mem_lost U).mpr ⟨inU,event⟩) hy
    have next : E.seen U (h+1) = E.seen U h ∪ E.lost U h := by
      ext x
      rw [Finset.mem_union,mem_seen,mem_seen,mem_lost]
      constructor
      · rintro ⟨xu,v,hv,event⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with rfl|lt
        · exact .inr ⟨xu,event⟩
        · exact .inl ⟨xu,v,lt,event⟩
      · rintro (⟨xu,v,hv,event⟩|⟨xu,event⟩)
        · exact ⟨xu,v,Nat.lt_succ_of_lt hv,event⟩
        · exact ⟨xu,h,Nat.lt_succ_self h,event⟩
    rw [next,Finset.card_union_of_disjoint sep,sumLt,ih]

theorem distinct_total :
    sumLt (fun v => (E.lost U v).card) M ≤ U.card := by
  rw [E.seen_card]
  exact Finset.card_le_card fun _ hx => ((E.mem_seen U).mp hx).1

variable [DecidableEq ι] (K : ℕ → Finset ι)

/-- Delete only recorded segments still present in the original kept set. -/
noncomputable def after (v : ℕ) : Finset ι := K v \ E.lost U v

theorem after_sub (v : ℕ) : E.after U K v ⊆ K v :=
  fun _ hx => (Finset.mem_sdiff.mp hx).1

theorem mem_after {x : ι} {v : ℕ} (sub : K v ⊆ U) :
    x ∈ E.after U K v ↔ x ∈ K v ∧ ∀ t, (x,t,v) ∉ E.events := by
  rw [after,Finset.mem_sdiff,mem_lost]
  exact ⟨fun h => ⟨h.1,fun t e => h.2 ⟨sub h.1,t,e⟩⟩,
    fun h => ⟨h.1,fun ⟨_,t,e⟩ => h.2 t e⟩⟩

/-- A transfer spends no additional budget when the source accounting
already removed every occurrence of the same native cut. -/
theorem after_eq (v : ℕ) (sub : K v ⊆ U)
    (already : ∀ x ∈ K v, ∀ t, (x,t,v) ∉ E.events) : E.after U K v = K v := by
  ext x
  rw [E.mem_after U K sub]
  exact ⟨And.left,fun hx => ⟨hx,already x hx⟩⟩

theorem deficit :
    sumLt (fun v => U.card - (E.after U K v).card) M ≤
      sumLt (fun v => U.card - (K v).card) M + U.card := by
  have prefixBound (h : ℕ) :
      sumLt (fun v => U.card - (E.after U K v).card) h ≤
        sumLt (fun v => U.card - (K v).card) h + sumLt (fun v => (E.lost U v).card) h := by
    induction h with
    | zero => simp [sumLt]
    | succ h ih =>
      have step : (K h).card ≤ (E.after U K h).card + (E.lost U h).card :=
        Finset.card_le_card_sdiff_add_card
      simp only [sumLt]
      omega
  exact (prefixBound M).trans (Nat.add_le_add_left (E.distinct_total U) _)

end CutLog

variable {k h : ℕ} {ι : Type*} [DecidableEq ι]

/-- The extra n in retained_finite is sufficient for the entire history
of staggered cuts, provided the earlier losses were charged without using
that allowance. The result also holds with repeated sightings of a cut. -/
theorem retained_with_subset (E : CutLog (m k) ι) (U : Finset ι) (K : ℕ → Finset ι)
    (sub : ∀ v, v < m k → K v ⊆ U) (hk : 0 < k)
    (R : ℕ → RoundStats (m k) (rounds (m k))) (assigned : ℕ → ℕ)
    (once : sumLt assigned h ≤ U.card)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (accounted : sumLt (fun v => U.card - (K v).card) (m k) ≤
      sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
        m k * (R i).pending (rounds (m k))) h) :
    ∃ v : Fin (m k), E.after U K v.val ⊆ U ∧
      128*k * (U.card - (E.after U K v.val).card) ≤ U.card := by
  have cap (v : Fin (m k)) : E.after U K v.val ⊆ U :=
    (E.after_sub U K v.val).trans (sub v.val v.isLt)
  obtain ⟨v,bound⟩ := retained_finite (h:=h) (n:=U.card) hk R assigned
    (fun v => (E.after U K v).card) once starts
    ((E.deficit U K).trans (Nat.add_le_add_right accounted _))
  exact ⟨v,cap v,bound⟩

theorem retained_after_cuts (E : CutLog (m k) ι) (U : Finset ι) (K : ℕ → Finset ι)
    (sub : ∀ v, v < m k → K v ⊆ U) (hk : 0 < k)
    (R : ℕ → RoundStats (m k) (rounds (m k))) (assigned : ℕ → ℕ)
    (once : sumLt assigned h ≤ U.card)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (accounted : sumLt (fun v => U.card - (K v).card) (m k) ≤
      sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
        m k * (R i).pending (rounds (m k))) h) :
    ∃ v : Fin (m k), 128*k * (U.card - (E.after U K v.val).card) ≤ U.card := by
  obtain ⟨v,_,bound⟩ := retained_with_subset E U K sub hk R assigned once starts accounted
  exact ⟨v,bound⟩

end MISR.Integration.Destination.Native
