module
public import BirthRecover
@[expose] public section

namespace MISR.Integration.Destination.Native.Birth
open MISR.Walk MISR.Cost

variable {M k h : ℕ} {ι : Type*}

/-- Select a realizing installation, with no version or label supplied. -/
noncomputable def extract (d : Option (Snapshot M)) : Option (Start M) := by
  classical
  exact if h : ∃ a : Start M, ∃ z, d = some z ∧ z.saw a.stamp ∧ a.j = z.j then
    some h.choose else none

theorem extract_iff {d : Option (Snapshot M)} {w : Versions M × ℕ} :
    (∃ a, extract d = some a ∧ a.stamp = w) ↔ ∃ z, d = some z ∧ z.saw w := by
  unfold extract
  split
  · rename_i h
    obtain ⟨z,eq,seen,_⟩ := h.choose_spec
    constructor
    · rintro ⟨a,he,rfl⟩
      rw [← Option.some.inj he]
      exact ⟨z,eq,seen⟩
    · rintro ⟨y,u,hit⟩
      have yz := Option.some.inj (u.symm.trans eq)
      subst y
      exact ⟨_,rfl,Snapshot.unique seen hit⟩
  · rename_i no
    constructor
    · rintro ⟨a,ha,_⟩
      contradiction
    · rintro ⟨z,eq,hit⟩
      obtain ⟨a,rod,stamp⟩ := (Snapshot.read hit).2
      exact (no ⟨a,z,eq,stamp.symm ▸ hit,rod⟩).elim

/-- Reserve the entire threatened version, even if there was no loss.
The singleton set of times suffices for this conservative charge. -/
noncomputable def reserve (E : ι → Option (Snapshot M)) : Recordings M ι where
  born x := extract (E x)
  visits _ t _ _ := {z | t = 0 ∧ z.rev = false}

def Risk (d : Option (Snapshot M)) (v : ℕ) :=
  ∃ z, d = some z ∧ ∃ P : Versions M, ∃ n, z.saw (P,n) ∧ 0 < P.size ∧ P.atIdx (n % P.size) = v

theorem risk_iff (E : ι → Option (Snapshot M)) (x : ι) (v : ℕ) :
    Risk (E x) v ↔ ∃ t, (reserve E).Hit x t v := by
  constructor
  · rintro ⟨z,hz,P,n,saw,pos,who⟩
    obtain ⟨a,chosen,stamp⟩ := extract_iff.mpr ⟨z,hz,saw⟩
    let g : Visit a := ⟨_,_,_,_,.start,a.e,a.actual,false⟩
    exact ⟨0,a,chosen,g,⟨rfl,rfl⟩,(g.paid _).mpr (by rw [stamp]; exact ⟨pos,who⟩)⟩
  · rintro ⟨t,a,born,z,_,mark⟩
    obtain ⟨d,hd,saw⟩ := (extract_iff (d:=E x) (w:=a.stamp)).mp ⟨a,born,rfl⟩
    exact ⟨d,hd,_,_,saw,(z.paid _).mp mark⟩

/-- All possible birth residues across every intermediate stage and
orientation. No assignment of a family or label, or Tracked, is used. -/
theorem automatic (E : ι → Option (Snapshot M)) (U : Finset ι) :
    ∃ L : CutLog M ι, (∀ x v, x ∈ L.lost U v ↔ x ∈ U ∧ Risk (E x) v) ∧
      sumLt (fun v => (L.lost U v).card) M ≤ U.card := by
  refine ⟨(reserve E).ledger U,?_,(reserve E).all_times U⟩
  intro x v
  rw [(reserve E).lost_iff,risk_iff]

theorem automatic_retention (E : ι → Option (Snapshot (m k))) [DecidableEq ι] (U : Finset ι)
    (K : ℕ → Finset ι) (sub : ∀ v, v < m k → K v ⊆ U)
    (R : ℕ → RoundStats (m k) (rounds (m k))) (assigned : ℕ → ℕ)
    (once : sumLt assigned h ≤ U.card)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (prior : sumLt (fun v => U.card - (K v).card) (m k) ≤
      sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
        m k * (R i).pending (rounds (m k))) h + U.card) (hk : 0 < k) :
    ∃ v : Fin (m k), ∃ B ⊆ K v.val,
      (∀ x, x ∈ B ↔ x ∈ K v.val ∧ ¬ Risk (E x) v.val) ∧
      128*k * (U.card - B.card) ≤ U.card := by
  obtain ⟨v,B,hB,mem,small⟩ :=
    Recordings.retained U (reserve E) K sub R assigned once starts prior hk
  refine ⟨v,B,hB,?_,small⟩
  intro x
  rw [risk_iff,not_exists]
  exact mem x

end MISR.Integration.Destination.Native.Birth
