module
public import RoundAudit

/-!
# Restricting an opened path before transport

`clipOffers` records the entrywise images of all offered words on which the
transfer is defined. It is an upper bound on geometric availability when
additional breaks are required, for example if a switch splits. Any subfamily
of this relation still lifts. Equality of witness sets below concerns the
full image relation only.
-/
@[expose] public section
namespace MISR.Walk.Opened

def clipOffers {C : Type} (T : C → Option C) (B : Offers C) : Offers C :=
  fun i w' => ∃ u, B i u ∧ Carries T u w'

variable {C : Type} {m : Nat} {T : C → Option C} {B B' : Offers C}
    {w w' : Word C}

theorem clip_lift : LocalLift m T B (clipOffers T B) := by
  rintro i _ v _ ⟨u, hu, hc⟩
  exact ⟨u, hc, hu⟩

theorem clip_sub_lift
    (sub : ∀ i, i < m → ∀ v, 0 < v.length → B' i v → clipOffers T B i v) :
    LocalLift m T B B' :=
  fun i hi v hv h => clip_lift i hi v hv (sub i hi v hv h)

/-- A retained word has the same witnesses in the full image. -/
theorem clip_witness_iff (ht : PartialInjection T) (hc : Carries T w w') (i : Nat) :
    clipOffers T B i w' ↔ B i w := by
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [Carries.unique ht hc h]
  · exact fun h => ⟨w, h, hc⟩

/-- Any target factor lifts to the corresponding source factor.
Only the two copies per edge have to be carried. -/
theorem clip_factors
    (closed : ∀ i, i < m → ∀ x y z, B i (x ++ (y ++ z)) → B i y) :
    ∀ i, i < m → ∀ x y z,
      clipOffers T B i (x ++ (y ++ z)) → clipOffers T B i y := by
  rintro i hi x y z ⟨u, hu, hc⟩
  obtain ⟨a, tail, h, _, ht⟩ := hc.split_target
  obtain ⟨b, c, h', hb, _⟩ := ht.split_target
  rw [h, h'] at hu
  exact ⟨b, closed i hi a b c hu, hb⟩

/-- Even a noninjective map has at most one image for a given source word. -/
theorem target_unique {v : Word C} (h : Carries T w w') (h' : Carries T w v) :
    w' = v := by
  induction w generalizing w' v with
  | nil => cases w' <;> cases v <;> simp [Carries] at *
  | cons e w ih =>
    cases w' with
    | nil => simp [Carries] at h
    | cons a w' =>
      cases v with
      | nil => simp [Carries] at h'
      | cons b v =>
        simp only [Carries] at h h'
        have eq : a = b := Prod.ext (Option.some.inj (h.1.symm.trans h'.1))
          (Option.some.inj (h.2.1.symm.trans h'.2.1))
        rw [eq, ih h.2.2 h'.2.2]

/-- Push an arbitrary source cut forward without inventing either of the
unused extreme copies. -/
theorem split_source {x y : Word C} (h : Carries T (x ++ y) w') :
    ∃ u v, w' = u ++ v ∧ Carries T x u ∧ Carries T y v := by
  induction x generalizing w' with
  | nil => exact ⟨[], w', rfl, True.intro, h⟩
  | cons a x ih =>
    cases w' with
    | nil => simp [Carries] at h
    | cons b w' =>
      simp only [List.cons_append, Carries] at h
      obtain ⟨u, v, he, hu, hv⟩ := ih h.2.2
      exact ⟨b :: u, v, by rw [he, List.cons_append], ⟨h.1, h.2.1, hu⟩, hv⟩

/-- Both source cuts are allowed to fall exactly at path ends. -/
theorem carry_factor {x y z : Word C} (h : Carries T (x ++ (y ++ z)) w') :
    ∃ a b c, w' = a ++ (b ++ c) ∧ Carries T x a ∧ Carries T y b ∧ Carries T z c := by
  obtain ⟨a, tail, e₁, ha, ht⟩ := split_source h
  obtain ⟨b, c, e₂, hb, hc⟩ := split_source ht
  exact ⟨a, b, c, by rw [e₁, e₂], ha, hb, hc⟩

/-- When the entire path transfers, transporting all contiguous factors
and taking all factors of its image produce exactly the same words.
This requires no injectivity. -/
theorem clip_path_iff (h : Carries T w w') (v : Word C) :
    (∃ y, (∃ x z, w = x ++ (y ++ z)) ∧ Carries T y v) ↔
      ∃ a c, w' = a ++ (v ++ c) := by
  constructor
  · rintro ⟨y, ⟨x, z, rfl⟩, h'⟩
    obtain ⟨a, b, c, he, _, hb, _⟩ := carry_factor h
    exact ⟨a, c, by rw [he, target_unique hb h']⟩
  · rintro ⟨a, c, rfl⟩
    obtain ⟨x, tail, e₁, _, ht⟩ := h.split_target
    obtain ⟨y, z, e₂, hy, _⟩ := ht.split_target
    exact ⟨y, ⟨x, z, by rw [e₁, e₂]⟩, hy⟩

/-- With injectivity a prescribed carried word is a factor of the source
exactly when its own image is a factor of the target. -/
theorem carried_factor_iff {u v : Word C} (ht : PartialInjection T)
    (h : Carries T w w') (hu : Carries T u v) :
    (∃ x z, w = x ++ (u ++ z)) ↔ ∃ a c, w' = a ++ (v ++ c) := by
  rw [← clip_path_iff h v]
  constructor
  · exact fun hf => ⟨u, hf, hu⟩
  · rintro ⟨y, hy, hc⟩
    rwa [Carries.unique ht hu hc]

end MISR.Walk.Opened
