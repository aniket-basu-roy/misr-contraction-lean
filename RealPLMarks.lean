module
public import RealPLHit
@[expose] public section

/-! Distribute the nondiscarded actual input identifiers to their unique
atom. Lists are indexed by the original input identifiers, so the proof
does not require a global enumeration of all phase cells. -/
namespace MISR.Integration.Global.Landing
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Levels
open Lax610153.Extensions Lax610153.Required Lax610153.TimeRanges
open MISR.Walk MISR.Walk.Overlay
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h} {g : Rules ι}
    (A : Landing D t e) (adv : Advance g MateRound.neutralPolicy h e t)

noncomputable def atKey (a : A.Key) (i : A.FreshId) :
    Option {x // (A.P.pending a.1).cell a.2 x} :=
  if ha : a = (A.hit adv i).key then
    some ⟨(A.hit adv i).param.val,by rw [ha]; exact (A.hit adv i).param.property⟩
  else none

noncomputable def marks : A.Marks := fun a =>
  A.freshIds.attach.toList.filterMap (atKey A adv a)

theorem mem_marks (a : A.Key) (x : {x // (A.P.pending a.1).cell a.2 x}) :
    x ∈ A.marks adv a ↔ ∃ i : A.FreshId,
      (A.hit adv i).key = a ∧ (A.hit adv i).param.val = x.val := by
  rw [marks,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,found⟩
    unfold atKey at found
    split at found
    · rename_i ha
      exact ⟨i,ha.symm,congrArg Subtype.val (Option.some.inj found)⟩
    · contradiction
  · rintro ⟨i,ha,hx⟩
    refine ⟨i,by simp,?_⟩
    rw [atKey,dif_pos ha.symm]
    exact congrArg some (Subtype.ext hx)

theorem hit_mem (i : A.FreshId) :
    (A.hit adv i).param ∈ A.marks adv (A.hit adv i).key :=
  (A.mem_marks adv _ _).mpr ⟨i,rfl,rfl⟩

theorem marks_bound (a : A.Key) :
    (A.marks adv a).length ≤ A.freshIds.card := by
  unfold marks
  exact (List.length_filterMap_le ..).trans_eq (by simp)

variable {A}

theorem Prepared.hit_actual (p : A.Prepared) (adv : Advance g MateRound.neutralPolicy h e t)
    (i : A.FreshId) :
    ((p.family (A.marks adv)).treatment (A.hit adv i).key).actual (A.hit adv i).param :=
  p.actual _ _ _ (A.hit_mem adv i)

/-- Supply the same mark when an actual edge is presented using another
witness for the panel, pending interval or atom. -/
theorem witnessed_mem (A : Landing D t e) (adv : Advance g MateRound.neutralPolicy h e t)
    (i : A.FreshId) {j : Rod} (hj : j ∈ t.A.D) (bar : j.bar = S i.val)
    {f : Tick × Tick} (act : ActualEdge t.A t.book.R j f)
    {a : A.Key} (x : {x // (A.P.pending a.1).cell a.2 x})
    (left : (A.P.pending a.1).pair.tip false x.val = f.1) : x ∈ A.marks adv a := by
  obtain ⟨_,eq,prm,_⟩ := (A.hit adv i).identify hj bar act (a:=a) x.property left
  exact (A.mem_marks adv _ _).mpr ⟨i,eq,prm⟩

end MISR.Integration.Global.Landing
