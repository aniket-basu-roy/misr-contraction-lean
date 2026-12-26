module
public import FuseFresh
@[expose] public section

/-! Primitive adjacencies stay within a single parameter fiber and hence
survive every shift. Nonempty old cycles and newly installed cycles cannot
share a slot, since their ends have different status in the old layer. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Bands Lax610153.CyclicStrip Lax610153.Returns Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round

variable {k n l : ℕ} {J : Type} {old : Tick → Option Tick}
    {G : ℕ → Space l old} {P : Plan J ℝ (m k) G}
    {R : Round P} {U : Displays P} {out : ℕ → Space n R.next}
    {v : Fin (m k)} {j : Fin n}

variable (pk : R.Packed (R.table U) out)
    (f : Pieces (G v.val) (m k) v.val (s k)) (need : Slots R U out → Tick × Tick → Prop)

/- An output loop can carry an old loop or a fresh page. The two
possibilities are exclusive on the whole physical domain. -/
include pk in
theorem fragment_at (a : Loop (out v.val))
    (make : ∀ h : NewSlot R U out v a.val,
      ∃ g : Fragment (out v.val) a (m k) v.val (s k),
        (∀ t, ((out v.val).rows a.val).dom t → ∀ e : Tick × Tick,
          ((out v.val).rows a.val).Adj t e.1 e.2 → g.good e) ∧
        ∀ e, need ⟨(v,a.val),h⟩ e → g.good e) :
    ∃ g : Fragment (out v.val) a (m k) v.val (s k),
      (∀ b : Loop (G v.val), (out v.val).rows a.val = (G v.val).rows b.val →
        ∀ e, (f b).good e → g.good e) ∧
      (∀ t, ((out v.val).rows a.val).dom t → ∀ e : Tick × Tick,
        ((out v.val).rows a.val).Adj t e.1 e.2 →
        path (G v.val) e.1 e.2 ∨ R.BridgeEdge v e.1 e.2 → g.good e) ∧
      ∀ h : NewSlot R U out v a.val, ∀ e, need ⟨(v,a.val),h⟩ e → g.good e := by
  rcases R.loop_source U out pk v a.val a.property.2 a.property.1 with
    ⟨i,hc,live,row,table⟩ | birth
  · let b : Loop (G v.val) := ⟨i,live,hc⟩
    refine ⟨(f b).copy row table,?_,?_,fun h => (copied_not_new hc row h).elim⟩
    · intro c second e ok
      have eq : b = c := by
        obtain ⟨t,ht⟩ := live
        have same : (G v.val).rows c.val = (G v.val).rows i := second.symm.trans row
        let z := (((G v.val).rows i).entry t 0).1
        have left : (G v.val).rowAt i 0 t z := ⟨Nat.zero_le _,ht,rfl⟩
        have right : (G v.val).rowAt c.val 0 t z := by
          unfold Layer.rowAt
          rw [same]
          exact left
        exact Subtype.ext ((G v.val).row_unique left right).1
      subst c
      exact ok
    · intro t ht e adj eligible
      rw [row] at ht adj
      rcases eligible with oldEdge | added
      · have plain := (path_read oldEdge).2
        obtain ⟨q,hq,⟨eq,_⟩|⟨eq,_⟩⟩ := adj
        · exact (path_off_loop (j:=b) (x:=e.1) plain ⟨q,t,hq.le,ht,
            (congrArg Prod.fst eq).symm⟩).elim
        · exact (path_off_loop (j:=b) (x:=e.1) plain ⟨q+1,t,hq,ht,
            (congrArg Prod.fst eq).symm⟩).elim
      exact (R.inherited_disjoint v added ⟨i,t,ht,adj⟩).elim
  · have fresh : NewSlot R U out v a.val := ⟨a.property.1,birth⟩
    obtain ⟨g,internal,ok⟩ := make fresh
    exact ⟨g,fun c row => (copied_not_new c.property.2 row fresh).elim,
      fun t ht e ed _ => internal t ht e ed,fun _ => ok⟩

include pk in
theorem weave
    (cyc : ∀ j : Slots R U out, ((out j.val.1.val).rows j.val.2).cyclic = true)
    (make : ∀ a : Loop (out v.val), ∀ h : NewSlot R U out v a.val,
      ∃ g : Fragment (out v.val) a (m k) v.val (s k),
        (∀ t, ((out v.val).rows a.val).dom t → ∀ e : Tick × Tick,
          ((out v.val).rows a.val).Adj t e.1 e.2 → g.good e) ∧
        ∀ e, need ⟨(v,a.val),h⟩ e → g.good e) :
    ∃ g : Pieces (out v.val) (m k) v.val (s k),
      ∀ e, Kept (G v.val) f e ∨ R.BridgeEdge v e.1 e.2 ∨
        (∃ j : Slots R U out, j.val.1 = v ∧ need j e) → Kept (out v.val) g e := by
  choose g ok using fun a => fragment_at pk f need a (make a)
  refine ⟨g,fun e keep => ?_⟩
  have primitive (h : path (G v.val) e.1 e.2 ∨ R.BridgeEdge v e.1 e.2) :
      Kept (out v.val) g e := by
    have transfer := (R.packed_edges _ _ pk v e.1 e.2).trans (R.primitive_edges v _ e.1 e.2)
    obtain ⟨j,t,ht,adj⟩ := transfer.mpr (h.imp_left fun p => (path_read p).1)
    cases flag : ((out v.val).rows j).cyclic with
    | false => exact .inl ⟨j,flag,t,ht,adj⟩
    | true =>
      let a : Loop (out v.val) := ⟨j,⟨t,ht⟩,flag⟩
      exact .inr ⟨a,(ok a).2.1 t ht e adj h⟩
  rcases keep with (p | ⟨c,accept⟩) | bridge | ⟨⟨⟨w,j⟩,h⟩,eq,req⟩
  · exact primitive (.inl p)
  · obtain ⟨j,row,_⟩ := R.cycle_unchanged _ out pk v c.val c.property.2 c.property.1
    let a : Loop (out v.val) := ⟨j,by rw [row]; exact c.property⟩
    exact .inr ⟨a,(ok a).1 c row e accept⟩
  · exact primitive (.inr bridge)
  · change w = v at eq
    subst w
    let a : Loop (out v.val) := ⟨j,h.1,cyc ⟨(v,j),h⟩⟩
    exact .inr ⟨a,(ok a).2.2 h e req⟩

end MISR.Integration.Destination.Native.Render
