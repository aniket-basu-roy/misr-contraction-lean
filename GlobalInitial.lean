module
public import GlobalScene
@[expose] public section

/-! Compile the entire frame to a single zero-step path on each version. -/
namespace MISR.Integration.Global
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153.CyclicStrip
open Lax610153.RowAccounting (totalRows slots)
open Lax610153.StripFamily (protectedPairs onRing)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k : ℕ}
    {h : Level S B (m k) (s k)}

theorem initial_scene (init : Initial h.A h.book) :
    ∃ D : Scene h, D.size = 1 + 4 * m k := by
  obtain ⟨I,tile,card⟩ := idleTiling h.book
  have pair : Paired (idleLayer (s k)).path := by
    constructor <;> simp [idleLayer,Lax610153.Copies.PartialMatching]
  let mate := lookup h.book.P
  have member (x y : Tick) (a : (idleLayer (s k)).path x y) : x ∈ states h.book := a.elim
  have flipD : ∀ x ∈ states h.book, other x ∈ states h.book := fun _ hx => ⟨hx.1,hx.2⟩
  obtain ⟨G,g⟩ := pathLayer (mate:=mate) (n:=I.ncard) tile pair member flipD
    (fun x y p => False.elim p) (Nat.le_refl _)
  let L : ℕ → Space I.ncard mate := fun _ => G
  have no : ∀ v : Fin (m k), Live (L v.val) → False :=
    fun _ r => Bool.false_ne_true ((g.plain r.val).symm.trans r.property.1)
  let books : Catalog (m k) L :=
    ⟨fun v r => (no v r).elim,fun v r => (no v r).elim⟩
  have hist : Staggered (Set Cell) ℝ (m k) (oldOffers L) := by
    apply Staggered.initial
    intro v _ w offer
    have all := ((g.offers w).mp offer).2
    cases w with
    | nil => rfl
    | cons e l => exact (all e List.mem_cons_self).elim
  let M : Fin (m k) → Destination.Family (s k) := fun _ => idleLayer (s k)
  have rings : ∀ v, Lax610153.StripFamily.Rings h.book (M v).rings := by
    intro v
    constructor <;> simp [M,idleLayer]
  have til : Lax610153.RowAccounting.rendered h.book M (fun _ => I) := by
    intro v
    simpa [M,idleLayer,onRing] using tile
  let rows : NativeRows L M := fun _ _ hc => False.elim hc
  let D : Scene h :=
    ⟨I.ncard,mate,L,M,fun _ => I,books,hist,
      fun x y p => (lookup_iff h.book.pairs.matching x y).mp p,
      fun _ => uniqueRows G g.covered,rings,fun _ _ _ p => False.elim p,
      fun _ _ _ p => False.elim p,til,
      fun _ => ⟨fun _ _ p => False.elim p,fun _ hc => False.elim hc⟩,
      rows,fun _ _ hc => False.elim hc⟩
  have cost : totalRows D.M D.W = m k := by
    have e : slots (idleLayer (s k)) = ∅ := by ext; simp [slots,idleLayer]
    simp [totalRows,D,M,e,card,init.panel]
  refine ⟨D,?_⟩
  rw [Scene.size,cost,pad,init.panel,init.cost,init.common,Set.ncard_singleton,Set.ncard_empty]
  omega

theorem initial_state (hk : 0 < k) (d : ℕ) (start : h.q = ⟨V,∅⟩)
    (init : Initial h.A h.book) :
    ∃ q, 1 ≤ q ∧ q ≤ c k ∧ NativeState V h d q (fun _ => V) := by
  obtain ⟨D,eq⟩ := initial_scene init
  have high := (sizes hk).2.2.2.2.2.2.2
  have low : m k < 2 ^ m k := Nat.lt_two_pow_self
  refine ⟨1 + 4 * m k,by omega,by omega,fun _ => Finset.Subset.refl _,D,eq,?_⟩
  exact fun _ _ hi => Or.inl (by rw [start]; exact hi)

end MISR.Integration.Global
