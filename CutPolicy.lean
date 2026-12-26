module
public import CutOrigin
public import Lax610153Proofs.MovingBlock
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1} {D : Set (Slice s)}
    {F : Lax610153.Walks.System} {M : Family s}

def Moving (p : Slice s) := ∃ z ∈ time '' p.1.base, p.1.h z ≠ z ∧
  p.2 = block p.1.h p.1.num s p.1.shift z

/-- An unaddressed window must not silently claim all its returns.
Elementary cells provide a safe fallback. The loss theorem distinguishes
unaddressed returns explicitly from genuine residue cuts. -/
def Policy (F : Lax610153.Walks.System) (p : Slice s) (a : RowChart m i L p.1)
    (T : Fin s → Set ℝ) : Prop :=
  (Gap F p ∧ ∀ x y, piece p x y → kept p T x y) ∨
  ¬ Gap F p ∧ ((∃ o : Origin p a, T = o.tile) ∨
  (¬ Nonempty (Origin p a)) ∧
    ∀ x y, piece p x y → (kept p T x y ↔ a.book.F (x,y) = false))

def Partition (p : Slice s) (T : Fin s → Set ℝ) : Prop :=
  (∀ j, T j ⊆ p.2) ∧ (∀ j, (T j).OrdConnected) ∧ (∀ x ∈ p.2, ∃! j, x ∈ T j)

theorem elementary (a : RowChart m i L p.1) (reg : Regular p.1) (mv : Moving p) :
    ∃ T, Partition p T ∧ ∀ x y, piece p x y → (kept p T x y ↔ a.book.F (x,y) = false) := by
  obtain ⟨z,_,moves,eq⟩ := mv
  obtain ⟨I,interval,apart,cover,next,last,_⟩ :=
    moving_block_rows reg.numbering p.1.shift moves
  rw [← eq] at cover last
  let T (j : Fin s) := I j.val
  have sub (j : Fin s) : T j ⊆ p.2 := fun x hx => (cover x).mpr ⟨_,j.isLt,hx⟩
  have unique (x : ℝ) (hx : x ∈ p.2) : ∃! j, x ∈ T j := by
    obtain ⟨k,hk,hx⟩ := (cover x).mp hx
    refine ⟨⟨k,hk⟩,hx,?_⟩
    intro j hj
    apply Fin.ext
    exact Classical.byContradiction fun h =>
      Set.disjoint_left.mp (apart _ _ j.isLt hk h) hj hx
  refine ⟨T,⟨sub,fun j => (interval _ j.isLt).2,unique⟩,?_⟩
  have cold {x y : Tick} {j : Fin s} (e : arc p.1 (part p.1 (T j)) x y) :
      a.book.F (x,y) = false := by
    obtain ⟨v,hv,l,hl,w,hw,k,hk,st,rfl,rfl⟩ := e
    rcases st with ⟨lt,hv',rfl⟩|⟨_,step,_⟩
    · subst w
      have := a.len
      exact a.book.cold _ ⟨a.coord v,trivial,a.live v hv.1,l,by omega,.inl
        ⟨by rw [a.row v hv.1 _ hl]; exact (twice _).symm,(a.row v hv.1 _ hk).symm⟩⟩
    · have r : p.1.h (time v) ∈ T j := step ▸ hw.2
      by_cases enough : j.val+1 < s
      · have r' : p.1.h (time v) ∈ I (j.val+1) := by
          rw [← next _ enough]
          exact Set.mem_image_of_mem _ hv.2
        exact (Set.disjoint_left.mp (apart _ _ j.isLt enough (by omega)) r r').elim
      · have endp : time v ∈ I (s-1) := by
          rw [show s-1=j.val by omega]; exact hv.2
        exact (last _ endp (sub j r)).elim
  have save {x y : Tick} (e : arc p.1 (part p.1 p.2) x y) (g : a.book.F (x,y) = false) :
      ∃ j, arc p.1 (part p.1 (T j)) x y := by
    obtain ⟨v,hv,l,hl,w,hw,k,hk,st,rfl,rfl⟩ := e
    have len := a.len
    rcases st with ⟨lt,hv',rfl⟩|⟨last',step,rfl⟩
    · subst w
      obtain ⟨j,hj,_⟩ := unique _ hv.2
      exact ⟨j,v,⟨hv.1,hj⟩,l,hl,v,⟨hv.1,hj⟩,_,hk,.inl ⟨lt,rfl,rfl⟩,rfl,rfl⟩
    · have same : l = (L.rows a.slot).d := by omega
      subst l
      exact (Bool.false_ne_true (g.symm.trans (a.book.hot _ (a.turn _ hv.1 _ hw.1 step)))).elim
  intro x y e
  have sym : a.book.F (y,x) = a.book.F (x,y) := a.book.fswap (x,y)
  constructor
  · rintro ⟨j,h|h⟩
    · exact cold h
    · exact sym.symm.trans (cold h)
  · intro g
    rcases e with e|e
    · obtain ⟨j,hj⟩ := save e g
      exact ⟨j,.inl hj⟩
    · obtain ⟨j,hj⟩ := save e (sym.trans g)
      exact ⟨j,.inr hj⟩

theorem chooseTiles (a : RowChart m i L p.1) (reg : Regular p.1)
    (conv : p.2.OrdConnected) (dich : Moving p ∨ Gap F p) :
    ∃ T, Partition p T ∧ Policy F p a T := by
  classical
  by_cases gap : Gap F p
  · let j : Fin s := ⟨0,Nat.zero_lt_of_lt p.1.shift.isLt⟩
    let T (k : Fin s) : Set ℝ := if k = j then p.2 else ∅
    have tj : T j = p.2 := if_pos rfl
    refine ⟨T,⟨?_,?_,?_⟩,.inl ⟨gap,?_⟩⟩
    · intro k
      unfold T
      split <;> simp
    · intro k
      unfold T
      split
      · exact conv
      · infer_instance
    · intro t ht
      refine ⟨j,by change t ∈ T j; rwa [tj],fun k hk => ?_⟩
      by_contra ne
      simp [T,ne] at hk
    · exact fun x y e => ⟨j,by rw [tj]; exact e⟩
  by_cases ok : Nonempty (Origin p a)
  · obtain ⟨o⟩ := ok
    exact ⟨o.tile,⟨fun _ _ h => h.1,o.convex conv,o.unique⟩,.inr ⟨gap,.inl ⟨o,rfl⟩⟩⟩
  · obtain ⟨T,c,g⟩ := elementary a reg (dich.resolve_right gap)
    exact ⟨T,c,.inr ⟨gap,.inr ⟨ok,g⟩⟩⟩

abbrev Rows (m i : ℕ) (L : Space n mate) (M : Family s) :=
  ∀ C ∈ M.rings, RowChart m i L C

def Fitted (rows : Rows m i L M) (div : Division M.rings F D) (Z : Split F D) :=
  ∀ p, ∀ hp : p ∈ openedSet F D,
    Policy F p (rows p.1 (div.parent p hp.1)) (Z.cell p)

theorem fittedSplit (rows : Rows m i L M) (reg : ∀ C ∈ M.rings, Regular C)
    (div : Division M.rings F D) (why : Classified F D) :
    ∃ Z, Fitted rows div Z := by
  classical
  have ex (p : Slice s) (hp : p ∈ openedSet F D) :=
    chooseTiles (p:=p) (F:=F) (rows p.1 (div.parent p hp.1)) (reg _ (div.parent _ hp.1))
      (div.whole _ hp.1).2.1 (why p hp)
  let T (p : Slice s) := if h : p ∈ openedSet F D then (ex p h).choose
    else fun _ : Fin s => (∅ : Set ℝ)
  have good (p : Slice s) (hp : p ∈ openedSet F D) :
      Partition p (T p) ∧ Policy F p (rows p.1 (div.parent _ hp.1)) (T p) := by
    rw [show T p = (ex p hp).choose from dif_pos hp]
    exact (ex p hp).choose_spec
  exact ⟨⟨T,fun p hp => (good p hp).1.1,fun p hp => (good p hp).1.2.1,
    fun p hp => (good p hp).1.2.2⟩,fun p hp => (good p hp).2⟩

end MISR.Integration.Destination.Native
