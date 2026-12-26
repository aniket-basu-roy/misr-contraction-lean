module
public import NativeBridge
public import Lax610153.StripFamily
public import Lax610153Proofs.ClockBand
@[expose] public section

/-! Convert a finite family of upstream cyclic strips to the layer
representation. Every live entry is parametrized by the time of its
original base point, with the incoming port opposite the outgoing tick.
The user-specified cyclic permissions are stored unchanged. -/
namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (onRing Rings)
open MISR.Walk MISR.Walk.Overlay

variable {B : Cell} {T : Source B} {m s : ℕ} {u : Record T m s} {R : Set (Cycle s)} {n : ℕ}
    {mate : Tick → Option Tick}

structure RingRealization (u : Record T m s) (R : Set (Cycle s)) (perm : Cycle s → Word Tick → Prop)
    (G : Layer ℝ (Set Cell) ℝ n mate) : Prop where
  covered : ∀ x : Tick, G.covered x.1 ↔ onRing R x
  placed : ∀ C ∈ R, ∃ j, (G.rows j).cyclic = true ∧ (∃ t, (G.rows j).dom t) ∧
    (G.rows j).d+1 = C.len ∧ (∀ x : Tick, G.touches j x ↔ occupies C C.base x) ∧
    G.cyclicWords j = perm C
  rows : ∀ j, (∃ t, (G.rows j).dom t) → (G.rows j).cyclic = true ∧
    ∃ C ∈ R, (G.rows j).d+1 = C.len ∧ (∀ x : Tick, G.touches j x ↔ occupies C C.base x) ∧
      G.cyclicWords j = perm C
  count : Plan.Round.size G ≤ R.ncard
  rowCount : ∀ k, (∀ C ∈ R, C.len ≤ k) → rowsAt G ≤ R.ncard * k
  sharp : rowsAt G ≤ {p : Cycle s × ℕ | p.1 ∈ R ∧ p.2 < p.1.len}.ncard

private abbrev RingStrip := Strip ℝ (Set Cell) ℝ

private structure RingChart (C : Cycle s) (S : RingStrip) : Prop where
  cyclic : S.cyclic = true
  length : S.d+1 = C.len
  source : ∀ t, S.dom t → ∃ x ∈ C.base, ∀ i ≤ S.d, S.entry t i = other (C.row i x)
  dest : ∀ x ∈ C.base, S.dom (time x) ∧ ∀ i ≤ S.d, S.entry (time x) i = other (C.row i x)

private theorem compileRing {C : Cycle s} (h : Regular C) : ∃ S, RingChart C S := by
  obtain ⟨base,hb⟩ := h.band.nonempty
  let pt := atTime base
  let dom := fun t => pt t ∈ C.base
  have inv (x : Tick) (hx : x ∈ C.base) : pt (time x) = x := by
    have a := h.band.fixed _ hb _ hx
    exact Prod.ext (Prod.ext a.1 rfl) a.2
  have len : C.len - 1 + 1 = C.len := Nat.sub_add_cancel h.positive
  have lt {i} (hi : i ≤ C.len - 1) : i < C.len := by omega
  let val := fun i t => time (C.row i (pt t))
  have orient (i : ℕ) (hi : i ≤ C.len-1) : Oriented dom (val i) := by
    obtain ⟨c,hc,e⟩ := (h.maps i (lt hi)).read
    rcases hc.mono with inc|dec
    · left
      intro x y hx hy hxy
      exact le_of_eq_of_le (e _ hx) (le_of_le_of_eq (inc.monotone hxy) (e _ hy).symm)
    · right
      intro x y hx hy hxy
      exact le_of_eq_of_le (e _ hy) (le_of_le_of_eq (dec.antitone hxy) (e _ hx).symm)
  have inj (i : ℕ) (hi : i ≤ C.len-1) (x y : ℝ) (hx : dom x) (hy : dom y)
      (eq : val i x = val i y) : x = y := by
    obtain ⟨c,hc,e⟩ := (h.maps i (lt hi)).read
    exact hc.bij.1 ((e _ hx).symm.trans (eq.trans (e _ hy)))
  have img (i : ℕ) (hi : i ≤ C.len-1) :
      ConvexI (fun y => ∃ t, dom t ∧ val i t = y) := by
    rintro a b c ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ab bc
    obtain ⟨f,hf,e⟩ := (h.maps i (lt hi)).read
    have band := band_image h.band (h.maps i (lt hi)).fixed hf e
    obtain ⟨z,hz,ze⟩ := band.between
      (C.row i (pt x)) ⟨_,hx,rfl⟩ (C.row i (pt y)) ⟨_,hy,rfl⟩
      (atTime (C.row i (pt x)) b) ⟨rfl,rfl⟩ ab bc
    refine ⟨time z,by unfold dom; rwa [inv _ hz],?_⟩
    change time (C.row i (pt (time z))) = b
    rw [inv _ hz]
    exact congrArg time (show C.row i z = _ from ze)
  let S : RingStrip := {
    dom := dom
    convex := fun x y z hx hz l r => h.band.between (pt x) hx (pt z) hz (pt y) ⟨rfl,rfl⟩ l r
    d := C.len-1
    panel := fun i => (C.row i base).1.1
    port := fun i => !(C.row i base).2
    level := val
    oriented := orient
    inject := inj
    image := img
    cyclic := true }
  have liftAt (t : ℝ) (ht : dom t) (i : ℕ) (hi : i ≤ S.d) :
      S.entry t i = other (C.row i (pt t)) := by
    have a := (h.maps i (lt hi)).fixed base hb _ ht
    exact Prod.ext (Prod.ext a.1 rfl) (congrArg Bool.not a.2)
  refine ⟨S,rfl,len,fun t ht => ⟨_,ht,liftAt t ht⟩,?_⟩
  intro x hx
  have live : dom (time x) := by unfold dom; rwa [inv _ hx]
  exact ⟨live,fun i hi => by rw [liftAt _ live i hi,inv _ hx]⟩

private def emptyRing : RingStrip where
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

private theorem RingChart.touches {C : Cycle s} {G : Layer ℝ (Set Cell) ℝ n mate}
    {j : Fin n} (h : RingChart C (G.rows j)) (x : Tick) :
    G.touches j x ↔ occupies C C.base x := by
  constructor
  · rintro ⟨i,t,hi,ht,e⟩
    obtain ⟨y,hy,a⟩ := h.source _ ht
    rw [a _ hi] at e
    exact ⟨y,hy,i,by rw [← h.length,Nat.lt_succ_iff]; exact hi,e⟩
  · rintro ⟨y,hy,i,hi,e⟩
    obtain ⟨ht,a⟩ := h.dest _ hy
    rw [← h.length,Nat.lt_succ_iff] at hi
    exact ⟨i,time y,hi,ht,by rw [a _ hi]; exact e⟩

private theorem ring_separate {S : Fin n → RingStrip} (reg : Rings u R)
    {f : R ↪ Fin n}
    (valid : ∀ j t, (S j).dom t → ∃ C : R, f C = j ∧ RingChart C.val (S j)) :
    ∀ j i k r a b, i ≤ (S j).d → r ≤ (S k).d → (S j).dom a → (S k).dom b →
      (j ≠ k ∨ i ≠ r) → ((S j).entry a i).1 ≠ ((S k).entry b r).1 := by
  intro j i k r a b hi hr ha hb bad eq
  obtain ⟨C,hC,c⟩ := valid j a ha
  obtain ⟨D,hD,d⟩ := valid k b hb
  obtain ⟨x,hx,e⟩ := c.source a ha
  obtain ⟨y,hy,w⟩ := d.source b hb
  rw [e i hi,w r hr] at eq
  have il : i < C.val.len := by rwa [← c.length,Nat.lt_succ_iff]
  have rl : r < D.val.len := by rwa [← d.length,Nat.lt_succ_iff]
  have cd : C = D := Subtype.ext (reg.apart _ C.property _ D.property (D.val.row r y)
    ⟨x,hx,i,il,eq⟩ ⟨y,hy,r,rl,rfl⟩)
  subst D
  exact bad.elim (fun h => h (hC.symm.trans hD))
    (fun h => h ((reg.regular _ C.property).unique i il r rl x hx y hy eq).1)

private theorem ring_links {S : Fin n → RingStrip}
    (used : ∀ C ∈ R, ∀ x y, edges C C.base x y → mate x = some y)
    {f : R ↪ Fin n}
    (valid : ∀ j t, (S j).dom t → ∃ C : R, f C = j ∧ RingChart C.val (S j)) :
    ∀ j t, (S j).dom t → ∀ i, i < (S j).d →
    mate (flip ((S j).entry t i)) = some ((S j).entry t (i+1)) ∧
    mate ((S j).entry t (i+1)) = some (flip ((S j).entry t i)) := by
  intro j t ht i hi
  obtain ⟨C,_,c⟩ := valid j t ht
  obtain ⟨x,hx,e⟩ := c.source t ht
  rw [e i hi.le,e (i+1) hi,show ∀ y : Tick, flip (other y) = y from flip_flip]
  have il : i+1 < C.val.len := by rwa [← c.length,Nat.lt_succ_iff]
  have h : edges C.val C.val.base (C.val.row i x) (other (C.val.row (i+1) x)) :=
    .inl ⟨x,hx,i,Nat.lt_trans (Nat.lt_succ_self _) il,x,hx,i+1,il,
      .inl ⟨il,rfl,rfl⟩,rfl,rfl⟩
  exact ⟨used _ C.property _ _ h,used _ C.property _ _ h.symm⟩

private theorem live_rows_bound (G : Layer ℝ (Set Cell) ℝ n mate) (k : ℕ)
    (small : ∀ i, (∃ t, (G.rows i).dom t) → (G.rows i).d + 1 ≤ k) :
    rowsAt G ≤ Plan.Round.size G * k := by
  let l := liveIndices fun i => (G.rows i).dom
  change (l.map fun i => (G.rows i).d + 1).sum ≤ l.length * k
  have h : ∀ i ∈ l, (G.rows i).d + 1 ≤ k :=
    fun i hi => small i ((mem_liveIndices _ _).mp hi)
  clear_value l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun a ha => h _ (List.mem_cons_of_mem i ha))
      (h i List.mem_cons_self)

private theorem ring_sharp (G : Layer ℝ (Set Cell) ℝ n mate)
    (hf : R.Finite) (f : R ↪ Fin n)
    (valid : ∀ j t, (G.rows j).dom t → ∃ C : R, f C = j ∧ RingChart C.val (G.rows j)) :
    rowsAt G ≤ {p : Cycle s × ℕ | p.1 ∈ R ∧ p.2 < p.1.len}.ncard := by
  classical
  let l := liveIndices (fun i => (G.rows i).dom)
  have nd : l.Nodup := (List.nodup_finRange _).filter _
  have ok : ∀ i ∈ l.toFinset, ∃ C : R, f C = i ∧ RingChart C.val (G.rows i) := by
    intro i hi
    obtain ⟨a,ha⟩ := (mem_liveIndices _ _).mp (List.mem_toFinset.mp hi)
    exact valid i a ha
  let a := l.toFinset.sigma (fun i => Finset.range ((G.rows i).d + 1))
  have eq : a.card = rowsAt G := by
    simp only [a,Finset.card_sigma,Finset.card_range,List.sum_toFinset _ nd]
    rfl
  rw [← eq]
  let q := hf.toFinset.sigma fun c => Finset.range c.len
  let b := q.image (fun p => (p.1,p.2))
  have bb (p : Cycle s × ℕ) : p ∈ b ↔ p.1 ∈ R ∧ p.2 < p.1.len := by
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hw,hl⟩ := Finset.mem_sigma.mp hw
      exact ⟨hf.mem_toFinset.mp hw,Finset.mem_range.mp hl⟩
    · rintro ⟨h,l⟩
      exact Finset.mem_image.mpr ⟨⟨p.1,p.2⟩,Finset.mem_sigma.mpr
        ⟨hf.mem_toFinset.mpr h,Finset.mem_range.mpr l⟩,rfl⟩
  have eb : {p : Cycle s × ℕ | p.1 ∈ R ∧ p.2 < p.1.len} = ↑b := by
    ext p
    exact (bb p).symm
  rw [eb,Set.ncard_coe_finset]
  let pick (v : (i : Fin n) × ℕ) (h : v ∈ a) :=
    (ok v.1 (Finset.mem_sigma.mp h).1).choose
  have key (v : (i : Fin n) × ℕ) (h : v ∈ a) :
      f (pick v h) = v.1 ∧ RingChart (pick v h).val (G.rows v.1) :=
    (ok v.1 (Finset.mem_sigma.mp h).1).choose_spec
  rw [← Finset.card_attach (s:=a)]
  apply Finset.card_le_card_of_injOn (fun v => ((pick v.val v.property).val,v.val.2))
  · intro v _
    apply (bb _).mpr
    refine ⟨(pick v.val v.property).property,?_⟩
    change v.val.2 < (pick v.val v.property).val.len
    rw [← (key _ v.property).2.length]
    exact Finset.mem_range.mp (Finset.mem_sigma.mp v.property).2
  · intro v _ w _ e
    have h₁ : pick _ v.property = pick _ w.property := Subtype.ext (congrArg Prod.fst e)
    have h₂ := (key _ v.property).1.symm.trans ((congrArg f h₁).trans (key _ w.property).1)
    exact Subtype.ext (Sigma.ext h₂ (heq_of_eq (congrArg Prod.snd e)))

/-- Allocate one live strip for every upstream ring. Empty padding
allows all versions to use a common index bound. -/
theorem ringLayer (reg : Rings u R)
    (used : ∀ C ∈ R, ∀ x y, edges C C.base x y → mate x = some y)
    (pad : R.ncard ≤ n) (perm : Cycle s → Word Tick → Prop) :
    ∃ G : Layer ℝ (Set Cell) ℝ n mate, RingRealization u R perm G := by
  classical
  let _ := reg.finite.fintype
  have bound : Fintype.card R ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    simpa only [Set.ncard_def,← Set.coe_fintypeCard,ENat.toNat_natCast] using pad
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
  choose build good using fun C : R => compileRing (reg.regular C.val C.property)
  let p := fun j => ∃ C, f C = j
  let S := fun j => if h : p j then build h.choose else emptyRing
  let W := fun j => if h : p j then perm h.choose.val else fun _ => False
  have live (j : Fin n) (t : ℝ) (ht : (S j).dom t) : p j := by
    by_contra bad
    simp only [S,dif_neg bad] at ht
    exact ht
  have chart (j : Fin n) (t : ℝ) (ht : (S j).dom t) :
      ∃ C : R, f C = j ∧ RingChart C.val (S j) := by
    have h := live j t ht
    exact ⟨h.choose,h.choose_spec,by simp only [S,dif_pos h]; exact good _⟩
  let G : Layer ℝ (Set Cell) ℝ n mate :=
    ⟨S,ring_separate reg chart,ring_links used chart,W⟩
  have fill (C : R) : RingChart C.val (G.rows (f C)) ∧ G.cyclicWords (f C) = perm C.val := by
    have h : p (f C) := ⟨C,rfl⟩
    change RingChart C.val (S (f C)) ∧ W (f C) = perm C.val
    simp only [S,W,dif_pos h,f.injective h.choose_spec]
    exact ⟨good C,trivial⟩
  have count : Plan.Round.size G ≤ R.ncard := by
    let l := liveIndices (fun i => (S i).dom)
    have nd : l.Nodup := (List.nodup_finRange _).filter _
    have sub : l.toFinset ⊆ Finset.univ.image f := by
      intro i hi
      obtain ⟨t,ht⟩ := (mem_liveIndices _ i).mp (List.mem_toFinset.mp hi)
      obtain ⟨C,e⟩ := live _ t ht
      exact Finset.mem_image.mpr ⟨C,Finset.mem_univ _,e⟩
    change l.length ≤ R.ncard
    rw [← List.toFinset_card_of_nodup nd]
    refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ]
    simp only [Set.ncard_def,← Set.coe_fintypeCard,ENat.toNat_natCast,le_refl]
  refine ⟨G,?_,?_,?_,count,?_,ring_sharp G reg.finite f chart⟩
  · intro x
    constructor
    · rintro ⟨j,i,t,h⟩
      obtain ⟨C,rfl⟩ := live j t h.2.1
      exact ⟨C.val,C.property,((fill C).1.touches x).mp ⟨i,t,h⟩⟩
    · rintro ⟨C,hC,hx⟩
      let c : R := ⟨C,hC⟩
      exact ⟨f c,((fill c).1.touches x).mpr hx⟩
  · intro C hC
    let c : R := ⟨C,hC⟩
    obtain ⟨hc,e⟩ := fill c
    obtain ⟨x,hx⟩ := (reg.regular _ hC).band.nonempty
    exact ⟨f c,hc.cyclic,⟨time x,(hc.dest x hx).1⟩,hc.length,hc.touches,e⟩
  · rintro j ⟨t,ht⟩
    obtain ⟨C,rfl⟩ := live j t ht
    obtain ⟨hc,e⟩ := fill C
    exact ⟨hc.cyclic,C.val,C.property,hc.length,hc.touches,e⟩
  · intro k hk
    refine (live_rows_bound G k ?_).trans (Nat.mul_le_mul_right _ count)
    rintro j ⟨t,ht⟩
    obtain ⟨C,rfl⟩ := live j t ht
    exact (fill C).1.length.le.trans (hk _ C.property)

end MISR.Integration.Destination
