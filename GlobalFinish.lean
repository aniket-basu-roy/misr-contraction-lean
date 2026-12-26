module
public import GlobalWrite
@[expose] public section

/-!
A direct proof from one installation lemma, without the former global
schedule hypothesis, without a catalog after panel transport, and without
a bound on the cardinality of the initial stopped frame.
-/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.SegmentTrees Lax610153.GroupSweep Lax610153.SegmentDissection
open Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k : ℕ}

theorem Installation.powers (write : Installation B S k) (hk : 0 < k)
    (input : Free S V B) (g : Rules ι) (n : ℕ)
    (h : Level S B (m k) (s k)) (D : FrameData h) (T : Fin (m k) → Finset ι)
    (incl : ∀ v, T v ⊆ V) (ok : ∀ v, ∀ i ∈ T v, D.present v i)
    (stop : Stopped S B g (gap k ^ (n+1)) h.q)
    (active : 0 < n → h.A.M.Nonempty ∨ ¬Stopped S B g (gap k ^ n) h.q) :
    ∃ U z, (∀ v, U v ⊆ T v) ∧
      z ≤ 2 * h.q.free.card + (gap k ^ (n+1)) * h.A.M.ncard ∧
      2 * loss T U ≤ 14 * h.q.free.card + z ∧
      ∀ v, ∀ R ⊆ U v, ∀ first,
        ScaleChain B S (c k) (K k) (gap k) R first (gap k ^ (n+1)) D.size z := by
  induction n generalizing h D T with
  | zero =>
    refine ⟨T,0,fun _ => Finset.Subset.refl _,Nat.zero_le _,?_,?_⟩
    · simp [loss]
    · rw [pow_one]
      exact fun _ _ _ _ => .done
  | succ n ih =>
    let e := gap k ^ (n+1)
    have floor : gap k ≤ e := Nat.le_pow (Nat.succ_pos _)
    have he : 0 < e := lt_of_lt_of_le (lt_of_lt_of_le (by decide) (gap_lower hk).2) floor
    obtain ⟨hm,hs,_⟩ := sizes hk
    obtain ⟨t,adv⟩ := MateRound.advance_neutral_level
      (by omega : 0 < m k) (by omega : 0 < s k) g h he
    have load := loaded adv he (active (Nat.succ_pos _))
    rw [pow_succ' _ (n+1)] at stop ⊢
    obtain ⟨A⟩ := arrive hk adv load D
    obtain ⟨I⟩ := A.images
    obtain ⟨E,⟨w⟩⟩ := write adv load floor stop D A I
    obtain ⟨U,sub,live,paid⟩ := w.paid hk input adv load incl ok
    have subV : ∀ v, U v ⊆ V := fun v => (sub v).trans (incl v)
    obtain ⟨W,z,sub',price,charge,hist⟩ := ih t E U subV live adv.stop (fun _ => Or.inl load)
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
    · intro v R smaller first
      have toU := smaller.trans (sub' v)
      obtain ⟨Z,zsub,F,count,pack,cost⟩ := E.sweep v hk floor adv load
        (free_subset input (toU.trans (subV v))) (fun i hi => live v i (toU hi))
      refine .step zsub (fun _ => ?_) (w.growth hk) count pack cost
        (hist v Z (zsub.trans smaller) false)
      exact (Set.ncard_pos (t.A.plan.diagram.finite.subset t.A.plan.spines.sub)).mpr load

theorem Installation.scales (write : Installation B S k) (hk : 0 < k)
    (size : proper B) (input : Free S V B) :
    ScaleInput B S V k (c k) (K k) (gap k) := by
  let g : Rules ι := fun _ _ => ⟨∅,∅,1,zero_lt_one⟩
  obtain ⟨n,stop,prev⟩ := first_stop S B V g hk
  obtain ⟨_,hs,_⟩ := sizes hk
  obtain ⟨h,start,init⟩ := MateRound.initial_neutral_level size input (m k) (by omega : 0 < s k)
  have floor : gap k ≤ gap k ^ (n+1) := Nat.le_pow (Nat.succ_pos _)
  obtain ⟨q,one,cap,sub0,D,eq,present⟩ := initial_frame hk (gap k ^ (n+1)) start init
  subst q
  obtain ⟨U,z,sub,price,charge,hist⟩ := write.powers hk input g n h D (fun _ => V) sub0 present
    (by rw [start]; exact stop) (fun pos => Or.inr (by rw [start]; exact prev pos))
  simp only [start,init.marks,Set.ncard_empty,Nat.mul_zero,Nat.add_zero] at price charge
  obtain ⟨v,small⟩ := choose hk sub (by omega)
  have hd : 0 < gap k ^ (n+1) := lt_of_lt_of_le (lt_of_lt_of_le (by decide) (gap_lower hk).2) floor
  exact ⟨_,sub v,small,_,_,z,one,cap,price,frame size input hd stop (sub v) hk,
    hist v _ (Finset.Subset.refl _) true⟩

/-- All residual geometric obligations, for one advance on a given input. -/
def OneAdvance : Prop :=
  ∀ k, 2 < k → ∀ (ι : Type) (B : Cell), proper B →
    ∀ (S : ι → Segment) (V : Finset ι), Free S V B → Installation B S k

theorem linear_of_installation (make : OneAdvance) : LinearSegmentDissection := by
  refine linear_of_generic (W:=budget) (C:=1057*8712*17) (fun k _ => budget_le k) ?_
  intro k hk ι B size
  have pos : 0 < k := by omega
  obtain ⟨_,hc,_,hK,room,scale,large⟩ := shadow_room pos
  apply segment_bound_of_scales (by omega : 1 ≤ k) hc hK room scale large ι B size
  intro S V input
  exact Installation.scales (make k hk ι B size S V input) pos size input

theorem real_of_installation (make : OneAdvance) : RealEpsilonDissection :=
  real_of_linear (linear_of_installation make)

end MISR.Integration.Global
