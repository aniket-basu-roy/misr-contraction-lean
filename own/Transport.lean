module
public import MISR.Walk

/-!
# Simultaneous transport of a return certificate

The classifier on the target records the transported flags of the *origin*
round. These flags are independent of which edges are fresh in a later round.
The theorem transports a certificate for one whole carried word. It requires
no unchanged neighbors outside the word or unchanged version set after a cut.
It does not construct the geometric per-version lift or the origin certificate.
-/

@[expose] public section
namespace MISR.Walk

variable {C : Type} {m : Nat}
         {A B B' : Offers C} {T : C → Option C}
         {w w' : Word C} {F F' : Classifier C}

/-- Every version that offers a positive-length output offers its prescribed
input lift. The same lift works even if the set of witnesses shrinks. -/
theorem Carries.all_witnesses (hc : Carries T w w') (ht : PartialInjection T)
    (hl : LocalLift m T B B') (hw : 0 < w'.length) :
    ∀ i, i < m → B' i w' → B i w := by
  intro i hi hB'
  obtain ⟨v, hv, hB⟩ := hl i hi w' hw hB'
  rw [Carries.unique ht hc hv]
  exact hB

/-- Simultaneous lifting without first choosing a subfamily. The lift is
unique even among words for which no availability has been specified. -/
theorem simultaneous_lift_all (ht : PartialInjection T)
    (hl : LocalLift m T B B') (hw : 0 < w'.length)
    (hex : ∃ j, j < m ∧ B' j w') :
    ∃ u, Carries T u w' ∧ u.length = w'.length ∧
      (∀ v, Carries T v w' → v = u) ∧
      (∀ i, i < m → B' i w' → B i u) := by
  obtain ⟨j, hj, hj'⟩ := hex
  obtain ⟨u, hu, _⟩ := hl j hj w' hw hj'
  exact ⟨u, hu, hu.length_eq, fun _ hv => Carries.unique ht hv hu,
         hu.all_witnesses ht hl hw⟩

/-- Flag agreement on every pair whose two copies transfer. -/
def FlagTransport (T : C → Option C) (F F' : Classifier C) : Prop :=
  ∀ a b x y, T a = some x → T b = some y → F (a,b) = F' (x,y)

/-- Any partial injection admits such a destination classifier. -/
theorem PartialInjection.exists_flagTransport (ht : PartialInjection T)
    (F : Classifier C) : ∃ F', FlagTransport T F F' := by
  classical
  let test (e : C × C) : Prop :=
    ∃ a b, T a = some e.1 ∧ T b = some e.2 ∧ F (a,b) = true
  refine ⟨fun e => if test e then true else false, ?_⟩
  intro a b x y ha hb
  change F (a,b) = if test (x,y) then true else false
  split
  · next h =>
      obtain ⟨c,d,hc,hd,hf⟩ := h
      rw [ht a c x ha hc, ht b d y hb hd]
      exact hf
  · next h =>
      cases hf : F (a,b) with
      | false => rfl
      | true => exact False.elim (h ⟨a,b,ha,hb,hf⟩)

/-- The ordered flag sequence, including auxiliary and repeated edges, is
preserved, not just its total count. -/
theorem Carries.map_flags (hc : Carries T w w') (hf : FlagTransport T F F') :
    w.map F = w'.map F' := by
  induction w generalizing w' with
  | nil => cases w' <;> simp [Carries] at *
  | cons a u ih =>
    cases w' with
    | nil => simp [Carries] at hc
    | cons b v =>
      simp only [Carries] at hc
      have he : F a = F' b := hf _ _ _ _ hc.1 hc.2.1
      rw [List.map_cons, List.map_cons, he, ih hc.2.2]

theorem Carries.hits_eq (hc : Carries T w w') (hf : FlagTransport T F F') :
    hits F w = hits F' w' := by
  induction w generalizing w' with
  | nil => cases w' <;> simp [Carries, hits] at *
  | cons a u ih =>
    cases w' with
    | nil => simp [Carries] at hc
    | cons b v =>
      simp only [Carries] at hc
      have he : F a = F' b := hf _ _ _ _ hc.1 hc.2.1
      rw [hits, hits, he, ih hc.2.2]

/-- A cut at any target position pulls back to a cut of the input word. -/
theorem Carries.split_target {x y : Word C} (hc : Carries T w (x ++ y)) :
    ∃ u v, w = u ++ v ∧ Carries T u x ∧ Carries T v y := by
  induction x generalizing w with
  | nil => exact ⟨[], w, rfl, True.intro, hc⟩
  | cons a x ih =>
    cases w with
    | nil => simp [Carries] at hc
    | cons b w =>
      simp only [List.cons_append, Carries] at hc
      obtain ⟨u, v, eq, hu, hv⟩ := ih hc.2.2
      exact ⟨b :: u, v, by rw [eq, List.cons_append], ⟨hc.1, hc.2.1, hu⟩, hv⟩

theorem GapBound.transport {d : Nat} (hg : GapBound F d w)
    (hc : Carries T w w') (hf : FlagTransport T F F') : GapBound F' d w' := by
  intro x y z eq hy
  rw [eq] at hc
  obtain ⟨u, tail, hw, _, ht⟩ := hc.split_target
  obtain ⟨v, r, ht', hv, _⟩ := ht.split_target
  rw [ht'] at hw
  rw [← hv.length_eq]
  exact hg u v r hw (by rw [hv.hits_eq hf, hy])

/-- The data of BlockData with the actual witness tuple exposed. -/
def FixedBlockData (m : Nat) (A B : Offers C) (F : Classifier C)
    (w base : Word C) (P : Versions m) (lo : Nat) : Prop :=
  0 < P.size ∧ GapBound F base.length w ∧ Shared A P base ∧
  (∀ i, i < m → B i w → A i base) ∧
  (∀ i, i < m → A i base → ∃ k, k < P.size ∧ P.atIdx k = i) ∧
  (∀ k, k < P.size → B (P.atIdx k) w →
    ∀ b, lo ≤ b → b < lo + hits F w → b % P.size ≠ k)

theorem blockData_iff_fixed :
    BlockData m A B F w ↔
      ∃ base P lo, FixedBlockData m A B F w base P lo := Iff.rfl

/-- The old offer relation A, base, exact witness enumeration P and boundary
origin lo stay fixed. Only the post-round word and its offers are transported.
This statement can be applied repeatedly, including after endpoint cuts. -/
theorem FixedBlockData.transport {base : Word C} {P : Versions m} {lo : Nat}
    (h : FixedBlockData m A B F w base P lo)
    (ht : PartialInjection T) (hl : LocalLift m T B B')
    (hc : Carries T w w') (hf : FlagTransport T F F') (hw : 0 < w'.length) :
    FixedBlockData m A B' F' w' base P lo := by
  obtain ⟨hp, hg, shared, between, exactP, avoid⟩ := h
  have allW := hc.all_witnesses ht hl hw
  refine ⟨hp, hg.transport hc hf, shared, fun i hi hi' => between i hi (allW i hi hi'),
          exactP, ?_⟩
  intro k hk hB' b le lt
  rw [← hc.hits_eq hf] at lt
  exact avoid k hk (allW _ (P.valid k hk) hB') b le lt

/-- A transfer of an offered multiply returning walk preserves BlockData
relative to its origin round. This also works for one nonzero hit. -/
theorem BlockData.transport (h : BlockData m A B F w)
    (ht : PartialInjection T) (hl : LocalLift m T B B')
    (hc : Carries T w w') (hf : FlagTransport T F F') (hw : 0 < w'.length) :
    BlockData m A B' F' w' := by
  obtain ⟨base, P, lo, data⟩ := blockData_iff_fixed.mp h
  exact blockData_iff_fixed.mpr ⟨base, P, lo, data.transport ht hl hc hf hw⟩

/-- Apply LocalRound.block before transport. One target witness is enough
to obtain the certificate with its universal quantifiers over all witnesses. -/
theorem LocalRound.block_after_transfer (L : LocalRound m A B)
    (ht : PartialInjection T) (hl : LocalLift m T B B')
    (hf : FlagTransport T L.F F') (hw : 2 ≤ hits F' w')
    (hex : ∃ i, i < m ∧ B' i w') : BlockData m A B' F' w' := by
  have hpos : 0 < w'.length := by
    cases w' with
    | nil => simp [hits] at hw
    | cons => simp
  obtain ⟨i, hi, hi'⟩ := hex
  obtain ⟨w, hc, hB⟩ := hl i hi w' hpos hi'
  have hw' : 2 ≤ hits L.F w := by rw [hc.hits_eq hf]; exact hw
  exact (L.block i hi w hB hw').transport ht hl hc hf hpos

end MISR.Walk
