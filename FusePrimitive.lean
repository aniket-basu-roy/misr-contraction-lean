module
public import CarveSlot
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

theorem FreshPage.uncut_adj (p : FreshPage R U out v j) (u : Fin (s k))
    (t : ℝ) (ht : ((out v.val).rows j).dom t) (x y : Tick)
    (adj : ((out v.val).rows j).Adj t x y) :
    Uncut p.d.cycle u x y ∧ p.book.F (x,y) = false := by
  refine ⟨?_,p.book.cold (x,y) ⟨t,trivial,ht,adj⟩⟩
  let S := (out v.val).rows j
  let C := p.d.cycle
  let W := block C.h C.num (s k) u (S.level 0 t)
  have mem : forward S t 0 ∈ part C W := ⟨⟨t,ht,rfl⟩,(block_partition_at u _).1⟩
  refine ⟨S.level 0 t,⟨_,⟨t,ht,rfl⟩,rfl⟩,?_⟩
  obtain ⟨i,hi,eq⟩ := adj
  have step : arc C (part C W) (flip (S.entry t i)) (S.entry t (i+1)) := by
    have lt : i+1 < C.len := Nat.succ_lt_succ hi
    refine ⟨_,mem,i,lt_trans (Nat.lt_succ_self _) lt,_,mem,i+1,lt,.inl ⟨lt,rfl,rfl⟩,?_,?_⟩
    · rw [show C.row i (forward S t 0) = forward S t i from p.d.at_start ht i]
      rfl
    · rw [show C.row (i+1) (forward S t 0) = forward S t (i+1) from p.d.at_start ht _,
        forward,twice]
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl step
  · exact .inr step

theorem copied_not_new {i : Fin l} (cyc : ((G v.val).rows i).cyclic = true)
    (row : (out v.val).rows j = (G v.val).rows i) : ¬ NewSlot R U out v j := by
  rintro ⟨⟨t,ht⟩,b,internal,_,rows,_⟩
  have dom : (R.primitive v b).dom t := rows ▸ ht
  have ends := primitive_ends R internal
  obtain ⟨q,all⟩ := ends
  obtain ⟨x,hx,eq⟩ := (all t dom).1
  have old := (P.pending b.1).path x ((P.batch b).closed q x hx).1.1 q v.val v.isLt
  rw [← eq,← rows,row] at old
  rw [row] at ht
  exact Bool.false_ne_true ((old i _ t ⟨((G v.val).rows i).last_le true,ht,rfl⟩).symm.trans cyc)

end MISR.Integration.Destination.Native.Render
