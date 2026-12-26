module
public import CutPairs
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid)

/-- Recover the index from the *physical* half-open grid. -/
theorem gridCover (G : Grid ℝ) {x : ℝ} {w : ℕ} (lo : G.z 0 ≤ x) (hi : x < G.z w) :
    ∃ j < w, G.Own j x := by
  induction w with
  | zero => exact (not_lt.mpr lo hi).elim
  | succ w ih =>
    by_cases before : x < G.z w
    · obtain ⟨j,hj,hx⟩ := ih before
      exact ⟨j,by omega,hx⟩
    · exact ⟨w,by omega,before,hi⟩

theorem gridOrder (G : Grid ℝ) {x y : ℝ} {i j : ℕ}
    (hx : G.Own i x) (hy : G.Own j y) (h : x ≤ y) : i ≤ j := by
  by_contra! bad
  exact hx.1 (lt_of_le_of_lt h (G.below_later_mark hy bad))

private theorem tail_unique {α : Type} {l r u v : List α} {e : α}
    (uniq : (l ++ e :: u).Nodup) (eq : l ++ e :: u = r ++ e :: v) : u = v := by
  have right : (r ++ e :: v).Nodup := eq ▸ uniq
  rcases List.append_eq_append_iff.mp eq with ⟨b,hb,ht⟩|⟨b,hb,ht⟩
  · cases b with
    | nil => exact (List.cons.inj ht).2
    | cons f b =>
      have key := (List.cons.inj ht).1
      exact ((List.nodup_append.mp right).2.2 e (show e ∈ r by simp [hb,key])
        (e) (by simp) rfl).elim
  · cases b with
    | nil => exact (List.cons.inj ht).2.symm
    | cons f b =>
      have key := (List.cons.inj ht).1
      exact ((List.nodup_append.mp uniq).2.2 e (show e ∈ l by simp [hb,key])
        (e) (by simp) rfl).elim

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1}

/-- Local incidences in *unrestricted* geometric orbit lists. There is
no permission test, suffix, or phase index among the input fields. -/
structure OrbitChart (p : Slice s) (a : RowChart m i L p.1) where
  b : a.book.K
  rank : ℕ
  valid : rank < (a.book.system.family b).size
  who : (a.book.system.family b).atIdx rank = i
  enabled : rank ≠ a.book.system.omitted b
  width : a.book.system.width b ≤ s
  coord : ℝ → ℝ
  order : MonotoneOn coord p.2 ∨ AntitoneOn coord p.2
  range : ∀ t ∈ p.2, (a.book.system.grid b).z 0 ≤ coord t ∧
    coord t < (a.book.system.grid b).z (a.book.system.width b)
  step : ∀ x ∈ p.2, ∀ y ∈ p.2, y = p.1.h x →
    (a.book.system.grid b).f (coord x) = coord y ∨
    (a.book.system.grid b).f (coord y) = coord x
  ends : ∀ x ∈ part p.1 p.2, ∃ r t,
    a.book.system.pin b r (coord (time x)) = p.1.row (L.rows a.slot).d x ∧
    a.book.system.pin b t (coord (time x)) = other (p.1.row 0 x)
  lists : Set (Run a.book.system)
  belongs : ∀ R ∈ lists, R.b = b
  simple : ∀ R ∈ lists, R.path.Nodup
  disjoint : ∀ R ∈ lists, ∀ Q ∈ lists, ∀ e ∈ R.path, e ∈ Q.path → R = Q
  single : ∀ e : Tick × Tick, piece p e.1 e.2 → ∃ R ∈ lists, e ∈ R.path
  adjacent : ∀ e f : Tick × Tick, piece p e.1 e.2 → piece p f.1 f.2 →
    flip e.2 = f.1 → ∃ R ∈ lists, ∃ l t, R.path = l ++ e :: f :: t

namespace OrbitChart
variable (c : OrbitChart p a)

theorem suffixes :
    ∃ tail : Tick × Tick → Word Tick, ∀ e : Tick × Tick, piece p e.1 e.2 →
      (∃ R ∈ c.lists, ∃ l, R.path = l ++ e :: tail e) ∧
      ∀ f : Tick × Tick, piece p f.1 f.2 → flip e.2 = f.1 → tail e = f :: tail f := by
  classical
  have find (e : Tick × Tick) (he : piece p e.1 e.2) :
      ∃ t, ∃ R ∈ c.lists, ∃ l, R.path = l ++ e :: t := by
    obtain ⟨R,hR,g⟩ := c.single e he
    obtain ⟨l,t,eq⟩ := List.append_of_mem g
    exact ⟨t,R,hR,l,eq⟩
  let tail (e : Tick × Tick) := if he : piece p e.1 e.2 then (find e he).choose else []
  have entry (e : Tick × Tick) (h : piece p e.1 e.2) :
      ∃ R ∈ c.lists, ∃ l, R.path = l ++ e :: tail e := by
    simp only [tail,dif_pos h]
    exact (find e h).choose_spec
  have agree (e : Tick × Tick) (he : piece p e.1 e.2)
      {R : Run a.book.system} (hR : R ∈ c.lists) {l t} (g : R.path = l ++ e :: t) :
      tail e = t := by
    obtain ⟨Q,hQ,u,eq⟩ := entry e he
    have same : Q = R := c.disjoint Q hQ R hR e (by simp [eq]) (by simp [g])
    subst Q
    exact tail_unique (eq ▸ c.simple R hR) (eq.symm.trans g)
  refine ⟨tail,fun e he => ⟨entry e he,?_⟩⟩
  intro f hf adj
  obtain ⟨R,hR,l,t,eq⟩ := c.adjacent e f he hf adj
  have second : R.path = (l ++ [e]) ++ f :: t := by simp [eq]
  rw [agree e he hR eq,agree f hf hR second]

theorem build : ∃ o : Origin p a, o.b = c.b ∧ o.rank = c.rank ∧
    ∀ x ∈ p.2, (a.book.system.grid c.b).Own (o.idx x) (c.coord x) := by
  classical
  let G := a.book.system.grid c.b
  have cover (x : ℝ) (hx : x ∈ p.2) :=
    gridCover G (c.range x hx).1 (c.range x hx).2
  let j (x : ℝ) := if h : x ∈ p.2 then (cover x h).choose else 0
  have owns (x : ℝ) (hx : x ∈ p.2) :
      j x < a.book.system.width c.b ∧ G.Own (j x) (c.coord x) := by
    simp only [j,dif_pos hx]
    exact (cover x hx).choose_spec
  obtain ⟨tail,ok⟩ := c.suffixes
  refine ⟨⟨c.b,c.rank,c.valid,c.who,c.enabled,j,
    fun x hx => (owns x hx).1.trans_le c.width,?_,?_,?_,fun e => e :: tail e,?_,?_⟩,
    rfl,rfl,fun x hx => (owns x hx).2⟩
  · rcases c.order with up|down
    · exact .inl fun x hx y hy le => gridOrder G (owns x hx).2 (owns y hy).2 (up hx hy le)
    · exact .inr fun x hx y hy le => gridOrder G (owns y hy).2 (owns x hx).2 (down hx hy le)
  · intro x hx
    obtain ⟨r,t,hr,ht⟩ := c.ends x hx
    rw [← hr,← ht]
    exact ⟨a.book.system.owner_pin r (owns _ hx.2).1 (owns _ hx.2).2,
      a.book.system.owner_pin t (owns _ hx.2).1 (owns _ hx.2).2⟩
  · intro x hx y hy h
    have one (u v : ℝ) (hu : u ∈ p.2) (hv : v ∈ p.2) (e : G.f (c.coord u) = c.coord v) :
        j u + 1 = j v :=
      G.owner_unique (e ▸ (G.own_step _ _).mpr (owns _ hu).2) (owns _ hv).2
    exact (c.step x hx y hy h).imp (one x y hx hy) (one y x hy hx)
  · intro e he
    obtain ⟨R,hR,l,eq⟩ := (ok e he).1
    exact ⟨R,c.belongs R hR,l,eq⟩
  · exact fun e he => ⟨tail e,rfl,fun f hf g => ((ok e he).2 f hf g).symm⟩

end OrbitChart
end MISR.Integration.Destination.Native
