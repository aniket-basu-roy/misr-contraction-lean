module
public import NativeBridge
public import Lax610153.Strips
@[expose] public section

/-! An actual path tiling stores outgoing copies. The overlay stores incoming
copies. Parametrize each list by its first time interval, reverse its ports,
and preserve the original domains exactly, including isolated points. -/
namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Orientation Lax610153.Bands Lax610153.Schedules Lax610153.Strips
open MISR.Walk MISR.Walk.Overlay

private abbrev Up := Lax610153.Strips.Strip
private abbrev Down := MISR.Walk.Overlay.Strip ℝ (Set Cell) ℝ

variable {D : Set Tick} {P : Lax610153.Walks.System} {U : Set Lax610153.Strips.Strip}
  {mate : Tick → Option Tick} {n : ℕ}

structure PathRealization (D : Set Tick) (P : Lax610153.Walks.System)
    (U : Set Lax610153.Strips.Strip) (G : Layer ℝ (Set Cell) ℝ n mate) : Prop where
  covered : ∀ x : Tick, G.covered x.1 ↔ x ∈ D
  edge : ∀ x y, G.Primitive x y ↔ P x y
  plain : ∀ j, (G.rows j).cyclic = false
  offers : ∀ w, G.offer w ↔ Switches flip w ∧ ∀ e ∈ w, P e.1 e.2
  count : Plan.Round.size G ≤ U.ncard
  rowCount : rowsAt G ≤ (locations U).ncard

theorem strip_count (til : Tiling D P U) : U.ncard ≤ (locations U).ncard :=
  Set.ncard_le_ncard_of_injOn (fun u => (u,0)) (fun _ hu => ⟨hu,Nat.zero_le _⟩)
    (fun _ _ _ _ e => congrArg Prod.fst e) til.countable

private structure Compiled (u : Up) (s : Down) : Prop where
  plain : s.cyclic = false
  length : s.d = u.len
  source : ∀ t, s.dom t → ∃ x ∈ u.start, ∀ i ≤ u.len, s.entry t i = other (u.route x i)
  dest : ∀ x ∈ u.start, ∃ t, s.dom t ∧ ∀ i ≤ u.len, s.entry t i = other (u.route x i)

private theorem compilePath {u : Up} (h : Lax610153.Strips.Path P u) :
    ∃ s : Down, Compiled u s := by
  have hs : Band u.start := by
    have e : row u 0 = u.start := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change u.route y 0 ∈ u.start; rwa [h.beginAt y hy]
      · intro hx
        exact ⟨x,hx,h.beginAt x hx⟩
    rw [← e]
    exact h.interval _ (Nat.zero_le _)
  obtain ⟨base,hb⟩ := hs.nonempty
  let pt := atTime base
  let dom := fun t => pt t ∈ u.start
  have inv (x : Tick) (hx : x ∈ u.start) : pt (time x) = x := by
    have a := hs.fixed _ hb _ hx
    exact Prod.ext (Prod.ext a.1 rfl) a.2
  let val := fun i t => time (u.route (pt t) i)
  have orient (i : ℕ) (hi : i ≤ u.len) : Oriented dom (val i) := by
    obtain ⟨c,hc,e⟩ := h.transport i hi
    rcases hc.mono with inc|dec
    · left
      intro x y hx hy hxy
      exact le_of_eq_of_le (e _ hx) (le_of_le_of_eq (inc.monotone hxy) (e _ hy).symm)
    · right
      intro x y hx hy hxy
      exact le_of_eq_of_le (e _ hy) (le_of_le_of_eq (dec.antitone hxy) (e _ hx).symm)
  have inj (i : ℕ) (hi : i ≤ u.len) (x y : ℝ) (hx : dom x) (hy : dom y)
      (eq : val i x = val i y) : x = y := by
    obtain ⟨c,hc,e⟩ := h.transport i hi
    exact hc.bij.1 ((e _ hx).symm.trans (eq.trans (e _ hy)))
  have img (i : ℕ) (hi : i ≤ u.len) :
      ConvexI (fun y => ∃ t, dom t ∧ val i t = y) := by
    rintro a b c ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ab bc
    obtain ⟨z,hz,ze⟩ := (h.interval i hi).between
      (u.route (pt x) i) ⟨_,hx,rfl⟩ (u.route (pt y) i) ⟨_,hy,rfl⟩
      (atTime (u.route (pt x) i) b) ⟨rfl,rfl⟩ ab bc
    refine ⟨time z,by unfold dom; rwa [inv _ hz],?_⟩
    change time (u.route (pt (time z)) i) = b
    rw [inv _ hz]
    exact congrArg time (show u.route z i = _ from ze)
  let s : Down := {
    dom := dom
    convex := fun x y z hx hz l r => hs.between (pt x) hx (pt z) hz (pt y) ⟨rfl,rfl⟩ l r
    d := u.len
    panel := fun i => (u.route base i).1.1
    port := fun i => !(u.route base i).2
    level := val
    oriented := orient
    inject := inj
    image := img
    cyclic := false }
  have liftAt (t : ℝ) (ht : dom t) (i : ℕ) (hi : i ≤ u.len) :
      s.entry t i = other (u.route (pt t) i) := by
    have a := (h.interval i hi).fixed (u.route base i) ⟨_,hb,rfl⟩ (u.route (pt t) i) ⟨_,ht,rfl⟩
    exact Prod.ext (Prod.ext a.1 rfl) (congrArg Bool.not a.2)
  refine ⟨s,rfl,rfl,fun t ht => ⟨_,ht,liftAt t ht⟩,?_⟩
  intro x hx
  have live : dom (time x) := by unfold dom; rwa [inv _ hx]
  exact ⟨time x,live,fun i hi => by rw [liftAt _ live i hi,inv _ hx]⟩

private def vacant : Down where
  dom := fun _ => False
  convex := fun _ _ _ h => h.elim
  d := 0
  panel := fun _ => ∅
  port := fun _ => false
  level := fun _ => id
  oriented := fun _ _ => .inl (fun _ _ h => h.elim)
  inject := fun _ _ _ _ h => h.elim
  image := by rintro _ _ _ _ _ ⟨_,h,_⟩; contradiction
  cyclic := false

private structure Table (U : Set Up) (n : ℕ) where
  s : Fin n → Down
  u : Fin n → Up
  plain : ∀ i, (s i).cyclic = false
  valid : ∀ i t, (s i).dom t → u i ∈ U ∧ Compiled (u i) (s i)
  uniq : ∀ i j a b, (s i).dom a → (s j).dom b → u i = u j → i = j
  fill : ∀ z ∈ U, ∃ i, u i = z ∧ Compiled z (s i)

private theorem table_exists (til : Tiling D P U) (pad : U.ncard ≤ n) : Nonempty (Table U n) := by
  classical
  let _ := til.finite.fintype
  have bound : Fintype.card U ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    simpa only [Set.ncard_def,← Set.coe_fintypeCard,ENat.toNat_natCast] using pad
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
  choose build good using fun z : U => compilePath (til.valid z.val z.property)
  let p := fun i => ∃ z, f z = i
  let s := fun i => if h : p i then build h.choose else vacant
  let u := fun i => if h : p i then h.choose.val else (⟨∅,0,fun x _ => x⟩ : Up)
  have live (i : Fin n) (t : ℝ) (ht : (s i).dom t) : p i := by
    by_contra bad
    simp only [s,dif_neg bad] at ht
    exact ht
  refine ⟨s,u,?_,?_,?_,?_⟩
  · intro i
    by_cases h : p i
    · simp only [s,dif_pos h]
      exact (good _).plain
    · simp only [s,dif_neg h]
      rfl
  · intro i t ht
    have h := live i t ht
    simp only [s,u,dif_pos h]
    exact ⟨h.choose.property,good _⟩
  · intro i j a b ha hb e
    have hi := live i a ha
    have hj := live j b hb
    simp only [u,dif_pos hi,dif_pos hj] at e
    exact hi.choose_spec.symm.trans ((congrArg f (Subtype.ext e)).trans hj.choose_spec)
  · intro z hz
    let v : U := ⟨z,hz⟩
    have h : p (f v) := ⟨v,rfl⟩
    refine ⟨f v,?_⟩
    simp only [u,s,dif_pos h,f.injective h.choose_spec]
    exact ⟨rfl,good v⟩

private theorem Table.size (t : Table U n) (til : Tiling D P U) :
    liveCount (fun i => (t.s i).dom) ≤ U.ncard ∧
    ((liveIndices (fun i => (t.s i).dom)).map fun i => (t.s i).d + 1).sum ≤
      (locations U).ncard := by
  classical
  let l := liveIndices (fun i => (t.s i).dom)
  have nd : l.Nodup := (List.nodup_finRange _).filter _
  have alive {i : Fin n} (hi : i ∈ l.toFinset) : ∃ x, (t.s i).dom x :=
    (mem_liveIndices _ i).mp (List.mem_toFinset.mp hi)
  have ok {i : Fin n} (hi : i ∈ l.toFinset) : t.u i ∈ U ∧ Compiled (t.u i) (t.s i) := by
    obtain ⟨x,hx⟩ := alive hi
    exact t.valid i x hx
  have inj : Set.InjOn t.u (↑l.toFinset) := by
    intro i hi j hj e
    obtain ⟨a,ha⟩ := alive hi
    obtain ⟨b,hb⟩ := alive hj
    exact t.uniq _ _ _ _ ha hb e
  constructor
  · change l.length ≤ U.ncard
    rw [← List.toFinset_card_of_nodup nd,Set.ncard_eq_toFinset_card _ til.finite]
    exact Finset.card_le_card_of_injOn t.u
      (fun _ h => til.finite.mem_toFinset.mpr (ok h).1) inj
  · let a := l.toFinset.sigma (fun i => Finset.range ((t.s i).d + 1))
    have eq : a.card = (l.map fun i => (t.s i).d + 1).sum := by
      simp only [a,Finset.card_sigma,Finset.card_range,List.sum_toFinset _ nd]
    rw [← eq,Set.ncard_eq_toFinset_card _ til.countable]
    apply Finset.card_le_card_of_injOn (fun v => (t.u v.1,v.2))
    · intro v hv
      obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hv
      apply til.countable.mem_toFinset.mpr
      exact ⟨(ok hi).1, (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_eq (ok hi).2.length⟩
    · rintro ⟨i,k⟩ hi ⟨j,r⟩ hj e
      have e₁ : i = j := inj (Finset.mem_sigma.mp hi).1 (Finset.mem_sigma.mp hj).1
        (congrArg Prod.fst e)
      have e₂ : k = r := congrArg Prod.snd e
      rw [e₁,e₂]

private theorem Table.step (t : Table U n) (til : Tiling D P U) (j : Fin n) (a : ℝ)
    (ha : (t.s j).dom a) (i : ℕ) (hi : i < (t.s j).d) :
    P (flip ((t.s j).entry a i)) ((t.s j).entry a (i+1)) := by
  obtain ⟨hj,c⟩ := t.valid j _ ha
  obtain ⟨x,hx,e⟩ := c.source _ ha
  rw [c.length] at hi
  rw [e _ (Nat.le_of_lt hi), e _ hi, show ∀ y : Tick, flip (other y) = y from flip_flip]
  exact ((til.valid _ hj).trace _ hx).1 i hi

private theorem Table.location (t : Table U n) (til : Tiling D P U) (j : Fin n) (a : ℝ)
    (ha : (t.s j).dom a) (i : ℕ) (hi : i ≤ (t.s j).d) :
    flip ((t.s j).entry a i) ∈ D ∧ (t.u j,i) ∈ locations U ∧
      lies (t.u j) i ((t.s j).entry a i) := by
  obtain ⟨hj,c⟩ := t.valid j _ ha
  obtain ⟨x,hx,e⟩ := c.source _ ha
  rw [c.length] at hi
  rw [e _ hi, show ∀ y : Tick, flip (other y) = y from flip_flip]
  exact ⟨til.inside _ hj i hi ⟨x,hx,rfl⟩,⟨hj,hi⟩,x,hx,rfl⟩

private theorem Table.separate (t : Table U n) (til : Tiling D P U) :
    ∀ j i k r a b, i ≤ (t.s j).d → r ≤ (t.s k).d → (t.s j).dom a → (t.s k).dom b →
      (j ≠ k ∨ i ≠ r) → ((t.s j).entry a i).1 ≠ ((t.s k).entry b r).1 := by
  intro j i k r a b hi hr ha hb bad eq
  obtain ⟨hd,loc,hit⟩ := t.location til _ _ ha _ hi
  obtain ⟨_,loc',x,hx,ex⟩ := t.location til _ _ hb _ hr
  have pair : (t.u j,i) = (t.u k,r) :=
    (til.rows _ hd).unique ⟨loc,hit⟩ ⟨loc',x,hx,ex.trans eq.symm⟩
  exact bad.elim (fun h => h (t.uniq _ _ _ _ ha hb (congrArg Prod.fst pair)))
    (fun h => h (congrArg Prod.snd pair))

private theorem copy_alt {x y : Tick} (h : x.1 = y.1) : x = y ∨ x = other y := by
  by_cases eq : x.2 = y.2
  · exact Or.inl (Prod.ext h eq)
  · right
    refine Prod.ext h ?_
    change x.2 = (!y.2)
    cases a : x.2 <;> cases b : y.2 <;> simp_all

private theorem Table.covers (t : Table U n) (til : Tiling D P U)
    (flipD : ∀ x ∈ D, other x ∈ D) (G : Layer ℝ (Set Cell) ℝ n mate) (g : G.rows = t.s)
    (z : Tick) : G.covered z.1 ↔ z ∈ D := by
  constructor
  · rintro ⟨j,i,a,h⟩
    unfold Layer.rowAt at h
    rw [g] at h
    have hd := (t.location til j a h.2.1 i h.1).1
    rcases copy_alt (x:=z) (y:=flip ((t.s j).entry a i)) h.2.2.symm with e | e
    · exact e.symm ▸ hd
    · exact e.symm ▸ flipD _ hd
  · intro hz
    obtain ⟨⟨u,i⟩,⟨⟨hu,hi⟩,x,hx,ex⟩,_⟩ := til.rows z hz
    obtain ⟨j,_,c⟩ := t.fill _ hu
    obtain ⟨a,ha,e⟩ := c.dest _ hx
    refine ⟨j,i,a,?_⟩
    unfold Layer.rowAt
    rw [g,c.length,e i hi]
    exact ⟨hi,ha,ex⟩

private theorem Table.edges (t : Table U n) (til : Tiling D P U)
    (paired : Paired P) (stays : ∀ x y, P x y → x ∈ D)
    (G : Layer ℝ (Set Cell) ℝ n mate) (g : G.rows = t.s)
    (x y : Tick) : G.Primitive x y ↔ P x y := by
  unfold Layer.Primitive
  rw [g]
  constructor
  · rintro ⟨j,a,ha,i,hi,h⟩
    have p := t.step til j a ha i hi
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact p
    · exact paired.reverse _ _ p
  · intro p
    obtain ⟨⟨u,i⟩,⟨⟨hu,hi⟩,z,hz,ez⟩,_⟩ := til.rows x (stays x y p)
    obtain ⟨j,_,c⟩ := t.fill _ hu
    obtain ⟨a,ha,e⟩ := c.dest _ hz
    have h := (til.valid _ hu).trace z hz
    change i ≤ u.len at hi
    change (u.route z i).1 = x.1 at ez
    refine ⟨j,a,ha,?_⟩
    unfold MISR.Walk.Overlay.Strip.Adj
    rw [c.length]
    rcases copy_alt ez.symm with eq|eq
    · rw [eq] at p
      have lt := lt_of_le_of_ne hi (fun q => h.2.2 _ (q ▸ p))
      have endpt := paired.matching.1 _ _ _ p (h.1 i lt)
      exact ⟨i,lt,.inl ⟨eq.trans (by rw [e _ hi]; exact (flip_flip _).symm),
        endpt.trans (e _ lt).symm⟩⟩
    · rw [eq] at p
      cases i with
      | zero => exact (h.2.1 y p).elim
      | succ i =>
        have endpt := paired.matching.1 _ _ _ p (paired.reverse _ _ (h.1 i hi))
        exact ⟨i,hi,.inr ⟨eq.trans (e _ hi).symm,
          endpt.trans (by rw [e _ (Nat.le_of_lt hi)]; exact (flip_flip _).symm)⟩⟩

/-- A path tiling becomes an exact layer with a prescribed shared matching.
There may be additional matched pairs belonging to other versions.
Only edges from the given tiling become primitive. Empty padding slots
carry no vertices or permissions. -/
theorem pathLayer (til : Tiling D P U) (paired : Paired P)
    (stays : ∀ x y, P x y → x ∈ D) (flipD : ∀ x ∈ D, other x ∈ D)
    (actual : ∀ x y, P x y → mate x = some y) (pad : U.ncard ≤ n) :
    ∃ G : Layer ℝ (Set Cell) ℝ n mate, PathRealization D P U G := by
  obtain ⟨t⟩ := table_exists til pad
  let G : Layer ℝ (Set Cell) ℝ n mate := {
    rows := t.s
    separate := t.separate til
    links := fun j a ha i hi => by
      have p := t.step til j a ha i hi
      exact ⟨actual _ _ p,actual _ _ (paired.reverse _ _ p)⟩
    cyclicWords := fun _ _ => False }
  have edge := t.edges til paired stays G rfl
  obtain ⟨size,rows⟩ := t.size til
  refine ⟨G,t.covers til flipD G rfl,edge,t.plain,?_,size,rows⟩
  intro w
  constructor
  · rintro (rfl|path|⟨j,cyc,_⟩)
    · exact ⟨trivial,by simp⟩
    · obtain ⟨sw,steps⟩ := G.path_read path
      exact ⟨sw,fun e he => (edge _ _).mp (steps e he).1⟩
    · exact (Bool.false_ne_true ((t.plain j).symm.trans cyc)).elim
  · rintro ⟨sw,steps⟩
    exact G.read_offer sw (fun e he => ⟨(edge _ _).mpr (steps e he),
      fun j _ _ _ => t.plain j⟩)

end MISR.Integration.Destination
