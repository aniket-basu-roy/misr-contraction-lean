module
public import StaggerResult

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h

/-- Count the actual witnessing versions together with every crossed
residue. An overlap with the wholly omitted version is counted only once. -/
theorem witness_gap (V : Versions m) (w : Word (Copy P X)) (pos : 0 < V.size)
    (witness : Shared (oldOffers out) V w) (many : 2 ≤ hits R.flag w) :
    ∃ a : Label J m N, (∀ e ∈ w, R.flag e = true → ReturnAt B a e) ∧
      V.size + hits R.flag w ≤ (winners B a).size := by
  let j : Fin m := ⟨V.atIdx 0,V.valid 0 pos⟩
  obtain ⟨a,H,hp,all,_⟩ := R.installed_evidence U out h j (witness 0 pos) many
  have off := (all j).mp (witness 0 pos)
  have read := (R.phase_realized U (k:=j) off).2.2.1
  refine ⟨a,fun _ he => R.table_flagged U read he,?_⟩
  have idx (i : Nat) (hi : i < V.size) : ∃ k, k < H.P.size ∧ H.P.atIdx k = V.atIdx i := by
    let l : Fin m := ⟨V.atIdx i,V.valid i hi⟩
    have mx := (R.phase_realized U (k:=l) ((all l).mp (witness i hi))).1
    rw [hp]
    exact (winners_spec B a l).mpr mx
  have p : 0 < H.P.size := by obtain ⟨k,hk,_⟩ := idx 0 pos; omega
  let rank : Nat → Nat := fun i => if hi : i < V.size then (idx i hi).choose else 0
  have loc : ∀ i, i < V.size → rank i < H.P.size ∧ H.P.atIdx (rank i) = V.atIdx i := by
    intro i hi
    rw [show rank i = (idx i hi).choose by simp [rank,hi]]
    exact (idx i hi).choose_spec
  let lo := Phase.low (hits R.flag w) H.cell
  have cut := H.trace.avoid (B:=oldOffers out) (P:=H.P) (by
    intro k hk o e he f
    obtain ⟨b,d,inside,avoid⟩ := H.localPhase k hk o
    exact avoid _ (inside e he f).1 (inside e he f).2)
  rw [← hp]
  apply phase_gap V H.P (lo % H.P.size) _ pos (Nat.mod_lt _ p) rank loc
  intro i t hi ht same
  have hw := witness i hi
  rw [same,Nat.mod_add_mod] at hw
  exact cut _ (Nat.mod_lt _ p) hw (lo+t) (Nat.le_add_right _ _) (Nat.add_lt_add_left ht lo) rfl


end MISR.Walk.Overlay.Plan.Round

namespace MISR.Walk.Opened.Run
variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : System X C K m A M F} (Q : Run S)

/-- Exclusion by a phase cut concerns the required pair, even though a
one-jump word remains permitted by the separate transfer allowance. -/
theorem cut_one (one : Q.n = 1) {i : Nat}
    (valid : i < (S.family Q.b).size) (active : i ≠ S.omitted Q.b) :
    ¬ Q.permits ((S.family Q.b).atIdx i) ↔
      (Q.lo+1) % (S.family Q.b).size = i := by
  have last : Q.hi = Q.lo+1 := by unfold n at one; omega
  constructor
  · intro denial
    apply Classical.byContradiction
    intro ne
    apply denial
    refine ⟨i,valid,rfl,active,(zone_iff Q.order).mpr ?_⟩
    intro d lo hi
    rw [show d = Q.lo+1 by omega]
    exact ne
  · rintro cut ⟨j,hj,same,_,z⟩
    have eq := (S.family Q.b).distinct j i hj valid same
    exact no_internal_cut z _ (Nat.lt_succ_self _) (by omega) (cut.trans eq.symm)

theorem unique_cut (one : Q.n = 1) {i j : Nat}
    (hi : i < (S.family Q.b).size) (hj : j < (S.family Q.b).size)
    (ai : i ≠ S.omitted Q.b) (aj : j ≠ S.omitted Q.b)
    (ci : ¬ Q.permits ((S.family Q.b).atIdx i))
    (cj : ¬ Q.permits ((S.family Q.b).atIdx j)) : i = j :=
  ((Q.cut_one one hi ai).mp ci).symm.trans ((Q.cut_one one hj aj).mp cj)

end MISR.Walk.Opened.Run
