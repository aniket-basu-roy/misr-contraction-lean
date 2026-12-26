module
public import PathLayer
public import ReadLayer
@[expose] public section

/-! Lift a transferred path tiling through the upstream panel relation.
The old layer is allowed to contain cyclic strips as well. -/
namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {src : Lax610153.Predecessor.Source B}
    {N : Lax610153.Subdivision.Layout B} {G : Lax610153.Children.Family src N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} {M n p k : ℕ} {mate next : Tick → Option Tick}
    {L : ℕ → Layer ℝ (Set Cell) ℝ n mate}
    {O : ℕ → Layer ℝ (Set Cell) ℝ p next}
    {P : Lax610153.Walks.System}

/-- The no-merger guarantee in a bounded refinement lifts every switch.
In particular no interior switch needs a separate old parameter choice. -/
theorem pathLift (h : Bounded G H J K R V)
    {old : Layer ℝ (Set Cell) ℝ n mate} {out : Layer ℝ (Set Cell) ℝ p next}
    (source : ∀ w, Switches flip w → (∀ e ∈ w, P e.1 e.2) → old.offer w)
    (target : ∀ w, out.offer w →
      Switches flip w ∧ ∀ e ∈ w, moved (change G J R V) P e.1 e.2)
    {w : Word Tick} (hw : out.offer w) :
    ∃ u, Carries (fromChange h).send u w ∧ old.offer u := by
  obtain ⟨sw,edges⟩ := target w hw
  have walk : (fromChange h).walk (fun e => P e.1 e.2) w := by
    refine ⟨sw,?_⟩
    intro e he
    obtain ⟨x,y,sx,sy,a⟩ := edges e he
    exact ⟨(x,y),a,(change_iff h _ _).mpr sx,(change_iff h _ _).mpr sy⟩
  obtain ⟨u,c,s,a,_⟩ := (fromChange h).invert walk
  exact ⟨u,c,source u s a⟩

theorem readsOffers {i : ℕ} {A : Lax610153.StripFamily.Layer (s k)}
    (read : Reads L i A) :
    ∀ w, Switches flip w → (∀ e ∈ w, A.path e.1 e.2) → (L i).offer w := by
  intro w sw a
  exact (L i).read_offer sw (fun e he => read.paths _ _ (a e he))

theorem PathRealization.target {D : Set Tick} {U : Set Lax610153.Strips.Strip}
    {out : Layer ℝ (Set Cell) ℝ p next} (realized : PathRealization D P U out) :
    ∀ w, out.offer w → Switches flip w ∧ ∀ e ∈ w, P e.1 e.2 :=
  fun w => (realized.offers w).mp

theorem pathLifts (h : Bounded G H J K R V)
    {Q : Fin M → Lax610153.Walks.System}
    (source : ∀ i : Fin M, ∀ w, Switches flip w →
      (∀ e ∈ w, Q i e.1 e.2) → (L i.val).offer w)
    (target : ∀ i : Fin M, ∀ w, (O i.val).offer w →
      Switches flip w ∧ ∀ e ∈ w, moved (change G J R V) (Q i) e.1 e.2) :
    LocalLift M (fromChange h).send (oldOffers L) (oldOffers O) := by
  intro j hj w _ hw
  exact pathLift h (source ⟨j,hj⟩) (target ⟨j,hj⟩) hw

/-- No hypothesis about new walk lengths, shared witnesses, or old
cyclic permissions is required for the path part. -/
theorem pathLocalLift (h : Bounded G H J K R V)
    {A : Fin M → Lax610153.StripFamily.Layer (s k)}
    {D : Fin M → Set Tick} {U : Fin M → Set Lax610153.Strips.Strip}
    (read : ∀ i : Fin M, Reads L i.val (A i))
    (out : ∀ i : Fin M, PathRealization (D i)
      (moved (change G J R V) (A i).path) (U i) (O i.val)) :
    LocalLift M (fromChange h).send (oldOffers L) (oldOffers O) :=
  pathLifts h (Q:=fun i => (A i).path) (fun i => readsOffers (read i))
    (fun i => (out i).target)

end MISR.Integration.Destination
