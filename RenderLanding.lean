module
public import GlobalActual
@[expose] public section

/-! The path-only clause of Realized.source rules out extra live cyclic
slots, even isolated slots carrying no physical pairs. -/
namespace MISR.Integration.Global.Landing
open Lax610153.Groups Lax610153.Spines Lax610153.Levels
open Lax610153.TimeRanges Lax610153.CyclicStrip
open Lax610153.StripFamily (onRing)
open Destination Destination.Native Destination.Native.Reseal

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h}

theorem live_chart (A : Landing D t e) (v : Fin (m k))
    (j : Fin (capacity k D.size t.A.M.ncard)) (cyc : ((A.Y v.val).rows j).cyclic = true)
    (dom : ∃ x, ((A.Y v.val).rows j).dom x) :
    ∃ C : Cycle (s k), ∃ c : Chart (m k) v.val C, FullSlot c (A.Y v.val) ∧
      C.len ≤ 2^(m k) ∧ ((A.Y v.val).rows j).d + 1 = C.len ∧
      (∀ z, (A.Y v.val).touches j z ↔ occupies C C.base z) ∧
      (A.Y v.val).cyclicWords j = c.full := by
  obtain ⟨_,Z,_,_,_,away,_,_,_,_,_,_,cap,_,a,_,full⟩ := (A.out v).source
  obtain ⟨u,hu⟩ := dom
  let x := ((A.Y v.val).rows j).entry u 0
  have atZero : (A.Y v.val).rowAt j 0 u x.1 := ⟨Nat.zero_le _,hu,rfl⟩
  have hit : onRing (Z.next (D.M v)).rings x := by
    by_contra no
    exact Bool.false_ne_true ((away x no j 0 u atZero).symm.trans cyc)
  obtain ⟨C,hc,occ⟩ := hit
  obtain ⟨l,_,_,len,touch,table⟩ := full C hc
  obtain ⟨_,_,row⟩ := (touch x).mpr occ
  have same := ((A.Y v.val).row_unique atZero row).1
  subst l
  exact ⟨C,a C hc,full C hc,cap C hc,len,touch,table⟩

theorem live_cap (A : Landing D t e) (v : Fin (m k))
    (j : Fin (capacity k D.size t.A.M.ncard)) (cyc : ((A.Y v.val).rows j).cyclic = true)
    (dom : ∃ x, ((A.Y v.val).rows j).dom x) :
    ((A.Y v.val).rows j).d + 1 ≤ 2^(m k) := by
  obtain ⟨_,_,_,cap,len,_⟩ := A.live_chart v j cyc dom
  exact len.trans_le cap

end MISR.Integration.Global.Landing
