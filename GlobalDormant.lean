module
public import GlobalFinish
@[expose] public section

/-! A transfer with no surviving new actual demand needs no contraction,
regardless of the number or size of auxiliary pending intervals. -/
namespace MISR.Integration.Global
open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Cost
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}
    {D : FrameData h} {A : Landing D t e}

namespace Landing.Images
variable (I : A.Images)

noncomputable def frame : FrameData t where
  N := capacity k D.size t.A.M.ncard
  mate := priorMate h.book (change A.G A.J h.book.R t.book.R)
  L := A.Y
  M := I.M
  W := I.W
  cap := I.cap
  hist := A.hist
  common := by
    intro x y edge
    have pair := moved_matching A.pr.bounded.transfer h.book.pairs
    rw [A.pr.common]
    exact .inl ((lookup_iff pair.matching x y).mp edge)
  loc := fun v => (A.out v).unique
  rings := fun v => (I.ready v).cycles
  reverse := fun v => (I.ready v).paired.reverse
  away := fun v => (I.ready v).away
  tiling := I.tiling
  read := I.read
  charts := I.atlas
  installed := fun v C hc => (I.full v C hc).available

theorem lists : I.frame.lists ≤ m k * Destination.allowance k D.size t.A.M.ncard := by
  have each (v : Fin (m k)) : (I.W v).ncard + (I.M v).rings.ncard ≤
      Destination.allowance k D.size t.A.M.ncard :=
    (Nat.add_le_add (strip_count (I.tiling v))
      (ringSlots (M:=I.M v) (I.ready v).cycles).2).trans (I.price v)
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => each v)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at z
  exact z

end Landing.Images

def Demand (A : Landing D t e) : Prop :=
  ∃ i ∈ h.q.free \ t.q.free, ∃ j, j.bar = S i ∧ ∃ f, ActualEdge t.A t.book.R j f ∧
    ∃ a x, (A.P.pending a).pair.dom x ∧ (A.P.pending a).pair.tip false x = f.1 ∧
      (A.P.pending a).pair.tip true x = f.2

theorem dormant (I : A.Images) (none : ¬ Demand A) : Nonempty (Work I I.frame) := by
  let empty : RoundStats (m k) (rounds (m k)) :=
    ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
      by simp,by simp,by simp,by simp⟩
  refine ⟨fun _ => I.frame.lists,fun _ => 0,I.lists,Nat.zero_le _,
    fun _ _ => ⟨0,0,0,by simp,by simp,by simp,by simp,by simp⟩,le_rfl,
    empty,Nat.zero_le _,fun _ => ∅,by simp,fun _ => Option.none,
    fun _ _ old => old,?_⟩
  intro i hi j bar f act a x hx l r _ _ _
  exact (none ⟨i,hi,j,bar,f,act,a,x,hx,l,r⟩).elim

/-- Installation is needed only on a genuine fresh physical pair. -/
def ActiveInstallation : Prop :=
  ∀ k, 2 < k → ∀ (ι : Type) (B : Cell), proper B →
    ∀ (S : ι → Segment) (V : Finset ι), Free S V B →
    ∀ {g : Rules ι} {h t : Level S B (m k) (s k)} {e},
      Advance g MateRound.neutralPolicy h e t → t.A.M.Nonempty → gap k ≤ e →
      Stopped S B g (gap k * e) h.q →
      ∀ (D : FrameData h) (A : Landing D t e) (I : A.Images), Demand A →
        ∃ E : FrameData t, Nonempty (Work I E)

theorem of_active (write : ActiveInstallation) : OneAdvance := by
  intro k hk ι B size S V input g h t e adv nonempty floor stop D A I
  by_cases active : Demand A
  · exact write k hk ι B size S V input adv nonempty floor stop D A I active
  · exact ⟨I.frame,dormant I active⟩

theorem real_of_active (write : ActiveInstallation) : RealEpsilonDissection :=
  real_of_installation (of_active write)

end MISR.Integration.Global
