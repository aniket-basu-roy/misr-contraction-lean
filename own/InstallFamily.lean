module
public import InstallMate

/-! # Deriving a round with its exact list of nonempty initial signatures -/
@[expose] public section
namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind
variable {X J P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    (F : Family J X m L) (c : Complete X) (res : Fin m)

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem active_list :
    ∃ l : List (Label J m N), l.Nodup ∧
      (∀ a : Label J m N, a ∈ l ↔ a.2 ∈ (F.pending a.1).atoms) ∧
      l.length ≤ (F.ids.map fun i => (F.pending i).atoms.length).sum := by
  let raw : List (Label J m N) := F.ids.flatMap fun i =>
    (F.pending i).atoms.map fun s => (i,s)
  obtain ⟨l,nd,le,mem⟩ := trim raw
  refine ⟨l,nd,fun a => ?_,?_⟩
  · rw [mem,List.mem_flatMap]
    constructor
    · rintro ⟨i,_,g⟩
      obtain ⟨s,h,rfl⟩ := List.mem_map.mp g
      exact h
    · exact fun h => ⟨a.1,F.all _,List.mem_map.mpr ⟨a.2,h,rfl⟩⟩
  · simpa only [raw,List.length_flatMap,List.length_map] using le

noncomputable def initial := F.active_list.choose

noncomputable def round (full : ∀ i, (F.pending i).FullLegs)
    (D : DecisionData (F.plan c res)) (π : List (F.plan c res).Atom) :
    Plan.Round (F.plan c res) where
  D := D
  π := π
  active := F.initial
  nd := F.active_list.choose_spec.1
  mem := F.active_list.choose_spec.2.1
  full := full
  omitIndex a := (F.treatment a).omitIndex res
  convex a r := (F.treatment a).reserve_convex c res r
  closes a _ hk _ _ h := (F.treatment a).max_across c res hk h
  shorter a _ hk _ _ h _ ac := (F.treatment a).short_no_free c res hk h ac
  omitted a _ _ h :=
    ⟨(F.treatment a).omit_internal c res h,(F.treatment a).omit_spec c res h⟩

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [OrderedRing X] in
/-- A is the number of distinct initial signatures with a nonempty parameter
domain, counted once for each original link. Duplicate input identifiers
and empty signatures are not counted. -/
theorem initial_exact : F.initial.Nodup ∧
    (∀ a : Label J m N, a ∈ F.initial ↔ ∃ t, (F.pending a.1).cell a.2 t) ∧
    F.initial.length ≤ (F.ids.map fun i => (F.pending i).atoms.length).sum :=
  ⟨F.active_list.choose_spec.1,fun a =>
    (F.active_list.choose_spec.2.1 a).trans ((F.pending a.1).mem_atoms _),
    F.active_list.choose_spec.2.2⟩

end MISR.Walk.Marked.Family

