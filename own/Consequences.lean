module
public import Reversal
public import Span

/-!
# Complementary joins, empty primitives and transferred factors

The outside alternatives are an old path, or two old fragments and one join.
It is important that this list of alternatives has no rule closing it under
arbitrary concatenation. We prove the numerical multi-hit bound here to make
the connection to the original Walk module explicit.
-/
@[expose] public section
namespace MISR.Walk.Opened
variable {X C K : Type} [LT X] {m : Nat} {A B : Offers C} {M : Matching C}
    {F F' : Classifier C} {w w' : Word C} {S : System X C K m A M F}

/-- A factor of an old traversal or a single join of two old fragments.
This includes single returns across phase boundaries. -/
def otherWord (A : Offers C) (j : Nat) (w : Word C) : Prop :=
  ∃ x y, A j (x ++ (w ++ y)) ∨
    ∃ a e b, A j a ∧ A j b ∧ a ++ e :: b = x ++ (w ++ y)

theorem other_single (unflagged : ∀ j, j < m → ∀ v, A j v → hits F v = 0)
    {j : Nat} (hj : j < m) (h : otherWord A j w) : hits F w ≤ 1 := by
  have add (u v : Word C) : hits F (u ++ v) = hits F u + hits F v := by
    simp only [← Phase.filter_hits, List.filter_append, List.length_append]
  obtain ⟨x,y,h|⟨a,e,b,ha,hb,eq⟩⟩ := h
  · have hz := unflagged j hj _ h
    rw [add,add] at hz
    omega
  · have count := congrArg (hits F) eq
    rw [add,hits,unflagged j hj _ ha,unflagged j hj _ hb,add,add] at count
    split at count <;> omega

namespace System
variable (S : System X C K m A M F)

theorem covers_pieces (unflagged : ∀ j, j < m → ∀ v, A j v → hits F v = 0)
    (shapes : ∀ j, j < m → ∀ v, B j v → otherWord A j v ∨ S.offers j v) :
    S.Covers B := by
  intro j hj v hv two
  rcases shapes j hj v hv with ho|ho
  · have := other_single unflagged hj ho
    omega
  · exact ho

theorem empty_primitive {b : K} (h : S.d b = 0) (positive : 0 < S.width b)
    (i : Nat) (hi : i < m) : ∃ k, k < (S.family b).size ∧ (S.family b).atIdx k = i := by
  apply Classical.byContradiction
  intro missing
  have out : (S.family b).outside i := fun k hk eq => missing ⟨k,hk,eq⟩
  have data := S.old b 0 _ positive ((S.grid b).endpoint 0) false
  have absurd := data.2.2.2.2.2.2 i hi out [] (S.empty i hi) True.intro
  omega

theorem length_bound (cover : S.Covers B) (old : Invariant m A)
    (R : Versions m) (pos : 0 < R.size) (shared : Shared B R w) (multi : 2 ≤ hits F w) :
    w.length + 1 ≤ 2 ^ (m - R.size) :=
  circuit_bound old pos shared ((S.block cover (R.valid 0 pos) (shared 0 pos) multi).circuit shared multi)

end System

/-- A version only transfers a factor if every used copy survives and
the target switches agree. No extra terminal copies are requested. -/
def retained (T : C → Option C) (opp : C → C) (B : Offers C) : Offers C :=
  fun i v => clipOffers T B i v ∧ Switches opp v

theorem retained_iff {T : C → Option C} (ht : PartialInjection T) (opp : C → C)
    (hc : Carries T w w') (j : Nat) : retained T opp B j w' ↔ B j w ∧ Switches opp w' :=
  and_congr (clip_witness_iff ht hc j) Iff.rfl

/-- Recover one origin certificate and the same witness tuple after a cut.
The old word in the certificate is on the original copies. -/
theorem System.retained_evidence (S : System X C K m A M F) (cover : S.Covers B)
    {T : C → Option C} {opp : C → C} (ht : PartialInjection T) (hf : FlagTransport T F F')
    {j : Nat} (hj : j < m) (post : retained T opp B j w') (multi : 2 ≤ hits F' w') :
    ∃ (v : Word C) (H : PhaseEvidence m A B M F v), Carries T v w' ∧
      (∀ l, l < m → retained T opp B l w' → B l v) ∧
      FixedBlockData m A (retained T opp B) F' w' H.u H.P (Phase.low (hits F v) H.cell) := by
  have pos : 0 < w'.length := by
    cases w' with
    | nil => simp [hits] at multi
    | cons => simp
  obtain ⟨v,hv,hc⟩ := post.1
  have src : 2 ≤ hits F v := by rw [hc.hits_eq hf]; exact multi
  obtain ⟨R,_,sub⟩ := cover j hj v hv src
  obtain ⟨H,i,lim,hp,hu,_,_,_,_⟩ := R.derive cover sub src
  have lift : LocalLift m T B (retained T opp B) :=
    clip_sub_lift (fun _ _ _ _ h => h.1)
  refine ⟨v,H,hc,hc.all_witnesses ht lift pos,?_⟩
  exact (R.fix_record cover sub src H lim hp hu).transport ht lift hc hf pos

end MISR.Walk.Opened
