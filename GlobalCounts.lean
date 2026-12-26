module
public import GlobalActual
@[expose] public section

/-! Row and sweep bounds directly from the resealed frame. The history
bounds paths. The independently transported cap bounds the cyclic lists. -/
namespace MISR.Integration.Global.FrameData
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Spines
open Lax610153.SegmentTrees Lax610153.GroupSweep Lax610153.StripSchedule
open Lax610153.Predecessor Lax610153.Versions Lax610153.Levels
open Lax610153.SweepCharges Lax610153.Strips Lax610153.RowAccounting Lax610153.Spines
open Lax610153.Combs Lax610153Proofs MISR.Walk Destination
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι} (E : FrameData t)

theorem height (v : Fin (m k)) (u : Strip) (hu : u ∈ E.W v) :
    u.len + 1 ≤ 2^(m k) := by
  have valid := (E.tiling v).valid u hu
  obtain ⟨_,x,hx,_⟩ := (valid.interval 0 (Nat.zero_le _)).nonempty
  let V : MISR.Walk.Versions (m k) :=
    ⟨1, fun _ => v.val, by intro i j hi hj _; omega, fun _ _ => v.isLt⟩
  have cap := E.hist.bound V _ (show 0 < 1 by decide)
    (fun _ _ => (E.read v).path_word (valid.trace x hx).1)
  simp only [V,MISR.Walk.Overlay.rowWord,List.length_map,List.length_range] at cap
  exact cap.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

private theorem slots_count {α : Type} (U : Set α) (fin : U.Finite) (H : ℕ)
    (R : Set (α × ℕ)) (sub : ∀ p ∈ R, p.1 ∈ U ∧ p.2 < H) :
    R.ncard ≤ H * U.ncard := by
  have inc : R ⊆ U ×ˢ (Finset.range H : Set ℕ) := fun p hp =>
    ⟨(sub p hp).1,Finset.mem_range.mpr (sub p hp).2⟩
  refine (Set.ncard_le_ncard inc (fin.prod (Finset.finite_toSet _))).trans_eq ?_
  rw [Set.ncard_prod,Set.ncard_coe_finset,Finset.card_range,Nat.mul_comm]

noncomputable def lists := ∑ v, ((E.W v).ncard + (E.M v).rings.ncard)

theorem count : totalRows E.M E.W ≤ 2^(m k) * E.lists := by
  unfold totalRows lists
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [Nat.mul_add]
  exact Nat.add_le_add
    (slots_count _ (E.tiling v).finite _ _ (fun p hp =>
      ⟨hp.1,Nat.lt_of_succ_le ((Nat.succ_le_succ hp.2).trans (E.height v _ hp.1))⟩))
    (slots_count _ (E.rings v).finite _ _ (fun p hp =>
      ⟨hp.1,hp.2.trans_le (E.cap v _ hp.1)⟩))

theorem certified (v : Fin (m k)) (hk : 0 < k) (x : Lax610153.TimeRanges.Tick) (n : ℕ)
    (test : Lax610153.StripFamily.certified (E.M v) x n) :
    n ≤ s k * 2^(m k) := by
  obtain ⟨a,_,path|⟨C,hc,le,_⟩⟩ := test
  · exact (pathCap (v:=v) (E.read v) E.hist _ a path).trans
      (Nat.le_mul_of_pos_left _ (sBounds hk).1)
  · exact le.trans (Nat.mul_le_mul_left _ (E.cap v C hc))

theorem sweep (v : Fin (m k)) (hk : 0 < k) (he : gap k ≤ e)
    (adv : Advance g MateRound.neutralPolicy h e t) (loaded : t.A.M.Nonempty)
    {V : Finset ι} (input : Free S V B) (ok : ∀ i ∈ V, E.present v i) :
    ∃ U ⊆ V, ∃ F : Finset Region, F.card ≤ 2*E.size ∧
      Packed B S U (K k) e F ∧
      ((c k)^4)^2 * (V.card-U.card) ≤ 2*c k*(e*E.size) := by
  obtain ⟨j,room⟩ := slots_exist hk
  obtain ⟨I,ti,eq⟩ := idleTiling t.book
  have hs := (sizes hk).2.1
  have sp : 0 < s k := by omega
  have ready := readyOfTiling (E.rings v) (E.source.paired v) (E.source.sub v)
    (E.away v) (E.tiling v)
  obtain ⟨seen,rows,live⟩ := shadow t loaded (E.M v) (E.W v) I room.min sp room.fits
    ready (E.tiling v) (E.certified v hk) ti
  rw [eq] at rows
  have cap := rows.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ room.max) _).trans
    (E.vertex_cost v))
  obtain ⟨hc,_,gr,one,_,sq,_⟩ := shadow_room hk
  have high : ((c k)^4)^4 ≤ e :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos one)).trans (sq.trans he)
  have price := advance_contacts adv (lt_of_lt_of_le (lt_of_lt_of_le (by decide) (gap_lower hk).2) he)
  obtain ⟨U,small,F,count,pack,a,loss,_,amount⟩ :=
    stopped_charge (k:=shadowLevel j t loaded) (X:=shadowSheet j (E.M v) (E.W v) I)
      room.min hs gr (show 4 ≤ c k by omega) room.price rfl rfl high seen
      ⟨0,by have h4 := room.min; omega⟩ price input (fun i hi =>
        (E.present_protected (ok i hi)).imp_right (fun ⟨a,p,b⟩ => ⟨a,(live a).mpr p,b⟩))
  exact ⟨U,small,F,count.trans (Nat.mul_le_mul_left _ cap),widenPacked pack room.sweep,
    (Nat.mul_le_mul_left _ loss).trans
      (amount.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)))⟩

end MISR.Integration.Global.FrameData
