module
public import ResFull
public import ResOpen
public import ResGap
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Predecessor Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone)
open Birth (Change Stamps CarriesEdge)
variable {s m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {A C : Cycle s} {T U : Change} {F : Lax610153.Walks.System}
    {X W : Set ℝ} {fs : List Change} {x y : Tick} {e f : Tick × Tick}
    {u v w : Word Tick}
variable {M : Family s} {D : Set (Slice s)}

abbrev Atlas (m i : ℕ) (M : Family s) := ∀ C ∈ M.rings, Chart m i C

def Installed (rows : Atlas m i M) (L : Space n mate) :=
  ∀ C hc, (rows C hc).Available L

def Fits (rows : Atlas m i M) (div : Division M.rings F D) (Z : Split F D) :=
  ∀ p, ∀ hp : p ∈ openedSet F D,
    let c := rows p.1 (div.parent p hp.1)
    (∀ x y, piece p x y →
      (Gap F p ∨ c.flag (x,y) = false ∨ c.authorized (x,y)) → kept p (Z.cell p) x y) ∧
    (Gap F p ∨ ∀ w : Word Tick, Switches flip w →
      (∀ e ∈ w, kept p (Z.cell p) e.1 e.2) → c.permits w)

theorem refine_window (p : Slice s) (c : Chart m i p.1) (whole : wholePart p.1 p.2)
    (why : Moving p ∨ Gap F p) :
    ∃ T : Fin s → Set ℝ, Partition p T ∧
      (∀ x y, piece p x y →
        (Gap F p ∨ c.flag (x,y) = false ∨ c.authorized (x,y)) → kept p T x y) ∧
      (Gap F p ∨ ∀ w : Word Tick, Switches flip w →
        (∀ e ∈ w, kept p T e.1 e.2) → c.permits w) := by
  by_cases gap : Gap F p
  · let j := p.1.shift
    let T (k : Fin s) : Set ℝ := if k = j then p.2 else ∅
    have tj : T j = p.2 := if_pos rfl
    refine ⟨T,⟨?_,?_,?_⟩,?_,.inl gap⟩
    · intro k
      unfold T
      split <;> simp
    · intro k
      unfold T
      split
      · exact whole.2.1
      · infer_instance
    · intro t ht
      refine ⟨j,by change t ∈ T j; rwa [tj],fun k hk => ?_⟩
      by_contra ne
      simp [T,ne] at hk
    · exact fun x y e _ => ⟨j,by rw [tj]; exact e⟩
  obtain ⟨T,h,save,lift⟩ := c.reopen whole (why.resolve_right gap)
  exact ⟨T,h,fun x y e ok => save x y e (ok.resolve_left gap),.inr lift⟩

theorem refinement (rows : Atlas m i M) (div : Division M.rings F D) (why : Classified F D) :
    ∃ Z, Fits rows div Z := by
  classical
  have ex (p : Slice s) (hp : p ∈ openedSet F D) :=
    refine_window p (rows p.1 (div.parent p hp.1)) (div.whole _ hp.1) (why p hp)
  let T (p : Slice s) := if h : p ∈ openedSet F D then (ex p h).choose
    else fun _ : Fin s => (∅ : Set ℝ)
  have eq (p : Slice s) (hp : p ∈ openedSet F D) : T p = (ex p hp).choose := dif_pos hp
  have partn (p : Slice s) (hp : p ∈ openedSet F D) : Partition p (T p) := by
    rw [eq p hp]
    exact (ex p hp).choose_spec.1
  refine ⟨⟨T,fun p hp => (partn p hp).1,fun p hp => (partn p hp).2.1,
    fun p hp => (partn p hp).2.2⟩,?_⟩
  intro p hp
  dsimp only
  rw [eq p hp]
  exact (ex p hp).choose_spec.2
end MISR.Integration.Destination.Native.Reseal
