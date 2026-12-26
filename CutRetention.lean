module
public import CutPairs
public import CutLoss
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.Subdivision Lax610153.Transfer Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic MISR.Cost

/-- A demand names an actual output offer. Each occurrence may use a
different layer, refinement, chart, and even a different row capacity. -/
structure Demand {k : ℕ} (P : Versions (m k)) (label v : ℕ) where
  cell : Cell
  src : Source cell
  dst : Source cell
  layout : Layout cell
  children : Lax610153.Children.Family src layout
  H : Entry → Set ℝ
  J : Entry × Entry → Set ℝ
  K : Entry × Entry → Set ℝ
  q : ℕ
  b : ℕ
  n : ℕ
  r : Record src (m k) (s k)
  u : Record dst (m k) (s k)
  refinement : Bounded children H J K r.R u.R
  mate : Tick → Option Tick
  L : ℕ → Space n mate
  C : Family (s k)
  version : v < m k
  rows : Rows (m k) v (L v) C
  Y : Space (capacity k q b) (priorMate r (change children J r.R u.R))
  x : Tick
  y : Tick
  output : Realized refinement ⟨v,version⟩ L C rows q b Y
  input : Tracked rows (change children J r.R u.R) x y P label

def Demand.met {k : ℕ} {P : Versions (m k)} {label v : ℕ}
    (g : Demand P label v) := g.Y.offer [(g.x,g.y)]

variable {k h : ℕ} {ι : Type*}

/-- A finite segment set is enough. Neither the number of visits nor
the number of copies or scales is bounded in this construction. -/
structure Schedule (k : ℕ) (ι : Type*) where
  family : ι → Versions (m k)
  label : ι → ℕ
  need : (x : ι) → ℕ → (v : ℕ) → Set (Demand (family x) (label x) v)

namespace Schedule
variable (A : Schedule k ι) (U : Finset ι)

def Miss (x : ι) (t v : ℕ) := ∃ g ∈ A.need x t v, ¬g.met

theorem pay {x : ι} {t v : ℕ} (miss : A.Miss x t v) :
    0 < (A.family x).size ∧ (A.family x).atIdx (A.label x % (A.family x).size) = v := by
  obtain ⟨g,hg,fail⟩ := miss
  exact g.output.charge g.input fail

theorem singleVersion {x : ι} {t t' v v' : ℕ} (a : A.Miss x t v) (b : A.Miss x t' v') :
    v = v' := (A.pay a).2.symm.trans (A.pay b).2

noncomputable def witness (x : ι) : ℕ × ℕ := by
  classical
  exact if h : ∃ tv : ℕ × ℕ, A.Miss x tv.1 tv.2 then h.choose else (0,0)

theorem chosen {x : ι} (h : ∃ tv : ℕ × ℕ, A.Miss x tv.1 tv.2) :
    A.Miss x (A.witness x).1 (A.witness x).2 := by
  unfold witness
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def ledger : CutLog (m k) ι := by
  classical
  let bad := U.filter (fun x => ∃ tv : ℕ × ℕ, A.Miss x tv.1 tv.2)
  refine ⟨bad.toList.map (fun x => (x,A.witness x)),A.family,A.label,?_⟩
  intro x t v event
  obtain ⟨z,hz,hz'⟩ := List.mem_map.mp event
  have h := A.chosen (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2
  obtain ⟨rfl,eq⟩ := Prod.mk.inj hz'
  rw [eq] at h
  exact A.pay h

theorem lost_iff {x : ι} {v : ℕ} :
    x ∈ (A.ledger U).lost U v ↔ x ∈ U ∧ ∃ t, A.Miss x t v := by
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
    have ex : ∃ tv : ℕ × ℕ, A.Miss x tv.1 tv.2 := ⟨(t,v),miss⟩
    have who := A.singleVersion (A.chosen ex) miss
    refine ⟨xu,(A.witness x).1,?_⟩
    unfold ledger
    exact List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨xu,ex⟩),
      Prod.ext rfl (Prod.ext rfl who)⟩

variable [DecidableEq ι] (K : ℕ → Finset ι)

theorem after_iff {x : ι} {v : ℕ} (sub : K v ⊆ U) :
    x ∈ (A.ledger U).after U K v ↔ x ∈ K v ∧ ∀ t, ∀ g ∈ A.need x t v, g.met := by
  rw [CutLog.after,Finset.mem_sdiff,A.lost_iff]
  constructor
  · exact fun ⟨hx,ok⟩ => ⟨hx,fun t g hg => Classical.byContradiction
      (fun f => ok ⟨sub hx,t,g,hg,f⟩)⟩
  · exact fun ⟨hx,ok⟩ => ⟨hx,fun ⟨_,t,g,hg,f⟩ => f (ok t g hg)⟩

omit [DecidableEq ι] in
theorem aggregate :
    sumLt (fun v => ((A.ledger U).lost U v).card) (m k) ≤ U.card :=
  (A.ledger U).distinct_total U

theorem retained (sub : ∀ v, v < m k → K v ⊆ U) (hk : 0 < k)
    (R : ℕ → RoundStats (m k) (rounds (m k))) (assigned : ℕ → ℕ)
    (once : sumLt assigned h ≤ U.card)
    (starts : ∀ i, i < h → (R i).pending 0 ≤ assigned i)
    (accounted : sumLt (fun v => U.card - (K v).card) (m k) ≤
      sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
        m k * (R i).pending (rounds (m k))) h) :
    ∃ v : Fin (m k), ∃ B ⊆ K v.val,
      (∀ x, x ∈ B ↔ x ∈ K v.val ∧ ∀ t, ∀ g ∈ A.need x t v.val, g.met) ∧
      128*k * (U.card - B.card) ≤ U.card := by
  obtain ⟨v,_,bound⟩ := retained_with_subset (A.ledger U) U K sub hk R assigned once starts accounted
  exact ⟨v,_,(A.ledger U).after_sub U K v.val,fun _ => A.after_iff U K (sub _ v.isLt),bound⟩

end Schedule
end MISR.Integration.Destination.Native
