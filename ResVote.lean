module
public import ResRound
@[expose] public section
namespace MISR.Integration.Election
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open Lax610153.Groups Lax610153.TimeRanges
open scoped Classical
variable {ι α : Type} [Fintype ι]

noncomputable def tally (P : ι → Prop) : ℕ := (Finset.univ.filter P).card

theorem transpose (d : Finset α) (P : α → ι → Prop) :
    ∑ a ∈ d, tally (P a) = ∑ i : ι, (d.filter (fun a => P a i)).card := by
  simp only [tally,Finset.card_filter]
  rw [Finset.sum_comm]

theorem aggregate (d : Finset α) (live : d.Nonempty) (P : α → ι → Prop)
    (per : ∀ i, d.card ≤ 3 * (d.filter (fun a => P a i)).card) :
    ∃ a ∈ d, Fintype.card ι ≤ 3 * tally (P a) := by
  by_contra! h
  have small := Finset.sum_lt_sum_of_nonempty live h
  rw [Finset.sum_const,smul_eq_mul,← Finset.mul_sum,transpose] at small
  have big := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum,Nat.mul_comm (Fintype.card ι)] at big
  exact (Nat.not_le_of_gt small) big

variable {M N : ℕ} {J : Type} {mate : Tick → Option Tick} {L : ℕ → Destination.Space N mate}
    {B : Plan J ℝ M L}

theorem vote (D : DecisionData B) (p : ι → B.Point) :
    ∃ π ∈ orders D.atoms, Fintype.card ι ≤ 3 * tally (fun i => D.Accept π (D.key (p i))) := by
  let l := orders D.atoms
  let d := l.toFinset
  have nd : l.Nodup := orders_nodup _
  have size : d.card = l.length := List.toFinset_card_of_nodup nd
  have live : d.Nonempty := Finset.card_pos.mp (size.symm ▸ positive _)
  let W : Policy J ℝ M N := fun _ _ _ => False
  have per (i : ι) : d.card ≤ 3 * (d.filter (fun π => D.Accept π (D.key (p i)))).card := by
    have eq : d.filter (fun π => D.Accept π (D.key (p i))) =
        (l.filter (fun π => decide (Wins π (p i).atom (Rival W (p i))))).toFinset := by
      ext π
      simp only [d,Finset.mem_filter,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
      exact and_congr_right fun _ => (D.selected W π (p i)).symm
    rw [eq,size,List.toFinset_card_of_nodup (nd.filter _)]
    have b := (probability W D.atoms D.nd D.all (p i)).2.2.2
    rw [winsCount,List.countP_eq_length_filter] at b
    exact b
  obtain ⟨π,hπ,b⟩ := aggregate d live (fun π i => D.Accept π (D.key (p i))) per
  exact ⟨π,List.mem_toFinset.mp hπ,b⟩
end MISR.Integration.Election
