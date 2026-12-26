module
public import BirthVisit
@[expose] public section

namespace MISR.Integration.Destination.Native.Birth
open MISR.Walk MISR.Cost

/-- A segment may have no native return. The visits are allowed to
depend on the version and time, with arbitrarily many repetitions. -/
structure Recordings (M : ℕ) (ι : Type*) where
  born : ι → Option (Start M)
  visits : (x : ι) → ℕ → ℕ → (a : Start M) → Set (Visit a)

namespace Recordings
variable {M k h : ℕ} {ι : Type*} (A : Recordings M ι) (U : Finset ι)

noncomputable def entry (x : ι) : Versions M × ℕ :=
  match A.born x with
  | some a => a.stamp
  | none => (⟨0,id,by intro i j hi; omega,by intro i hi; omega⟩,0)

def Hit (x : ι) (t v : ℕ) : Prop :=
  ∃ a, A.born x = some a ∧ ∃ z ∈ A.visits x t v a, z.marked v

theorem pay {x : ι} {t v : ℕ} (hit : A.Hit x t v) :
    0 < (A.entry x).1.size ∧
      (A.entry x).1.atIdx ((A.entry x).2 % (A.entry x).1.size) = v := by
  obtain ⟨a,born,z,_,mark⟩ := hit
  rw [entry,born]
  exact (z.paid v).mp mark

theorem single {x : ι} {t t' v v' : ℕ} (a : A.Hit x t v) (b : A.Hit x t' v') :
    v = v' := (A.pay a).2.symm.trans (A.pay b).2

noncomputable def witness (x : ι) : ℕ × ℕ := by
  classical
  exact if h : ∃ tv : ℕ × ℕ, A.Hit x tv.1 tv.2 then h.choose else (0,0)

theorem chosen {x : ι} (h : ∃ tv : ℕ × ℕ, A.Hit x tv.1 tv.2) :
    A.Hit x (A.witness x).1 (A.witness x).2 := by
  unfold witness
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def ledger : CutLog M ι := by
  classical
  let bad := U.filter (fun x => ∃ tv : ℕ × ℕ, A.Hit x tv.1 tv.2)
  refine ⟨bad.toList.map (fun x => (x,A.witness x)),fun x => (A.entry x).1,
    fun x => (A.entry x).2,?_⟩
  intro x t v event
  obtain ⟨z,hz,hz'⟩ := List.mem_map.mp event
  have h := A.chosen (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2
  obtain ⟨rfl,eq⟩ := Prod.mk.inj hz'
  rw [eq] at h
  exact A.pay h

theorem lost_iff {x : ι} {v : ℕ} :
    x ∈ (A.ledger U).lost U v ↔ x ∈ U ∧ ∃ t, A.Hit x t v := by
  classical
  rw [CutLog.mem_lost]
  constructor
  · rintro ⟨xu,t,ev⟩
    unfold ledger at ev
    obtain ⟨z,hz,he⟩ := List.mem_map.mp ev
    have g := A.chosen (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2
    obtain ⟨rfl,eq⟩ := Prod.mk.inj he
    rw [eq] at g
    exact ⟨xu,t,g⟩
  · rintro ⟨xu,t,miss⟩
    have ex : ∃ tv : ℕ × ℕ, A.Hit x tv.1 tv.2 := ⟨(t,v),miss⟩
    have who := A.single (A.chosen ex) miss
    refine ⟨xu,(A.witness x).1,?_⟩
    exact List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨xu,ex⟩),
      by rw [← who]⟩

theorem all_times :
    sumLt (fun v => ((A.ledger U).lost U v).card) M ≤ U.card :=
  (A.ledger U).distinct_total U

/-- This bound counts native residue hits. A fallback deletion without
a residue is deliberately outside its statement. -/
theorem retained (D : Recordings (m k) ι) [DecidableEq ι]
    (K : ℕ → Finset ι) (sub : ∀ v, v < m k → K v ⊆ U)
    (R : ℕ → RoundStats (m k) (rounds (m k))) (assigned : ℕ → ℕ)
    (once : sumLt assigned h ≤ U.card)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (prior : sumLt (fun v => U.card - (K v).card) (m k) ≤
      sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
        m k * (R i).pending (rounds (m k))) h + U.card) (hk : 0 < k) :
    ∃ v : Fin (m k), ∃ B ⊆ K v.val,
      (∀ x, x ∈ B ↔ x ∈ K v.val ∧ ∀ t, ¬ D.Hit x t v.val) ∧
      128*k * (U.card - B.card) ≤ U.card := by
  let E := D.ledger U
  have baseline := totalSix R assigned once starts
  have add := E.deficit U K
  have cost : sumLt (fun v => U.card - (E.after U K v).card) (m k) ≤ 8*U.card := by omega
  obtain ⟨v,hv,small⟩ := chooseVersion (fun i => U.card - (E.after U K i).card)
    (show 0 < m k by unfold m; omega) cost
  refine ⟨⟨v,hv⟩,E.after U K v,E.after_sub U K v,?_,?_⟩
  · intro x
    change x ∈ (D.ledger U).after U K v ↔ x ∈ K v ∧ ∀ t, ¬ D.Hit x t v
    rw [CutLog.after,Finset.mem_sdiff,D.lost_iff]
    exact ⟨fun g => ⟨g.1,fun t ht => g.2 ⟨sub v hv g.1,t,ht⟩⟩,
      fun g => ⟨g.1,fun ⟨_,t,ht⟩ => g.2 t ht⟩⟩
  · have eq : m k = 8*(128*k) := by unfold m; omega
    conv at small => lhs; lhs; rw [eq]
    rw [Nat.mul_assoc] at small
    exact Nat.le_of_mul_le_mul_left small (by decide)

end Recordings
end MISR.Integration.Destination.Native.Birth
