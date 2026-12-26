module
public import GlobalStage
@[expose] public section

/-! Simultaneous descents at powers of the new ratio. -/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k : ℕ}

theorem reserve_room (k : ℕ) : 128 * m k ≤ gap k := by
  unfold m gap gapFor
  exact Nat.le_trans (by omega : 128 * (16 * (64 * k)) ≤ (1057 * 8712) * k)
    (Nat.le_of_lt Nat.lt_two_pow_self)

theorem carry {g : Rules ι} {h t : Level S B (m k) (s k)} {e : ℕ}
    (a : Advance g MateRound.neutralPolicy h e t) (hk : 0 < k) :
    2 * (e * t.A.M.ncard + t.q.free.card) ≤
      2 * h.q.free.card + (gap k * e) * h.A.M.ncard := by
  have increment := Global.advance_spine_charge a
  have le : h.A.M.ncard ≤ t.A.M.ncard :=
    Set.ncard_le_ncard a.marks (t.A.plan.diagram.finite.subset t.A.plan.spines.sub)
  have scale := congrArg (fun n : ℕ => e * n) (Nat.sub_add_cancel le)
  rw [Nat.mul_add] at scale
  have two : 2 ≤ gap k := le_trans (by decide) (gap_lower hk).2
  have cap := Nat.mul_le_mul_right h.A.M.ncard (Nat.mul_le_mul_right e two)
  rw [Nat.mul_assoc 2] at cap
  omega

theorem Local.powers (L : Local B S V k) (hk : 0 < k) (g : Rules ι) (n : ℕ)
    (h : Level S B (m k) (s k)) (q : ℕ) (T : Fin (m k) → Finset ι)
    (inv : L.inv h (gap k ^ (n+1)) q T)
    (stop : Stopped S B g (gap k ^ (n+1)) h.q)
    (active : 0 < n → h.A.M.Nonempty ∨ ¬Stopped S B g (gap k ^ n) h.q) :
    ∃ U z, (∀ v, U v ⊆ T v) ∧
      z ≤ 2 * h.q.free.card + (gap k ^ (n+1)) * h.A.M.ncard ∧
      2 * loss T U ≤ 14 * h.q.free.card + z ∧
      ∀ v, Descent B S (U v) k v (gap k ^ (n+1)) q z := by
  induction n generalizing h q T with
  | zero =>
    refine ⟨T,0,fun _ => Finset.Subset.refl _,Nat.zero_le _,?_,?_⟩
    · simp [loss]
    · rw [pow_one]
      exact fun _ => .done
  | succ n ih =>
    let e := gap k ^ (n+1)
    have floor : gap k ≤ e := Nat.le_pow (Nat.succ_pos _)
    have he : 0 < e := lt_of_lt_of_le (lt_of_lt_of_le (by decide) (gap_lower hk).2) floor
    obtain ⟨hm,hs,_⟩ := sizes hk
    obtain ⟨t,adv⟩ := MateRound.advance_neutral_level
      (by omega : 0 < m k) (by omega : 0 < s k) g h he
    have load := loaded adv he (active (Nat.succ_pos _))
    rw [pow_succ' _ (n+1)] at inv stop ⊢
    obtain ⟨r,U,sub,paid,draw,new⟩ := L.step adv load floor stop inv
    obtain ⟨W,z,sub',price,charge,hist⟩ := ih t r U new adv.stop (fun _ => Or.inl load)
    refine ⟨W,e * t.A.M.ncard + z,fun v => (sub' v).trans (sub v),?_,?_,?_⟩
    · have c := carry adv hk
      change z ≤ 2 * t.q.free.card + e * t.A.M.ncard at price
      change _ ≤ 2 * h.q.free.card + (gap k * e) * h.A.M.ncard
      omega
    · rw [loss_add sub sub']
      have d := paid.bound
      have price' := Global.advance_spine_charge adv
      have room := Nat.mul_le_mul_right t.A.M.ncard ((reserve_room k).trans floor)
      rw [show 128 * m k = 2 * (64 * m k) by omega, Nat.mul_assoc 2] at room
      omega
    · intro v
      obtain ⟨p,_⟩ := draw v
      exact .step { p with present := fun i hi => p.present i (sub' v hi) } (hist v)

end MISR.Integration.Global
