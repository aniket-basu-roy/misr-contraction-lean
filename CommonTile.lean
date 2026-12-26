module
public import BirthResult
@[expose] public section

/-! A switching walk kept by the subdivision has a single preimage tile.
This holds for empty lists as well, since a cycle carries a shift in Fin s. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s : ℕ} {p : Slice s} {T : Fin s → Set ℝ}

theorem adjacentTile (reg : Regular p.1) (partn : Partition p T)
    {e f : Tick × Tick} {j k : Fin s}
    (prev : edges p.1 (part p.1 (T j)) e.1 e.2)
    (next : edges p.1 (part p.1 (T k)) f.1 f.2) (conn : flip e.2 = f.1) : j = k := by
  obtain ⟨x,hx,a,ha,h⟩ := edge_position (Or.symm prev)
  obtain ⟨y,hy,b,hb,g⟩ := edge_position next
  have same := congrArg Prod.fst conn
  obtain ⟨_,rfl⟩ := reg.unique a ha b hb x hx.1 y hy.1 (h.trans (same.trans g.symm))
  exact (partn.2.2 _ (partn.1 _ hx.2)).unique hx.2 hy.2

theorem commonTile (reg : Regular p.1) (partn : Partition p T)
    {w : Word Tick} (sw : Switches flip w) (ke : ∀ e ∈ w, kept p T e.1 e.2) :
    ∃ j, ∀ e ∈ w, edges p.1 (part p.1 (T j)) e.1 e.2 := by
  induction w with
  | nil => exact ⟨p.1.shift,by simp⟩
  | cons e w ih =>
    obtain ⟨j,hj⟩ := ke e (by simp)
    cases w with
    | nil => exact ⟨j,by simpa only [List.mem_singleton,forall_eq] using hj⟩
    | cons f v =>
      obtain ⟨k,all⟩ := ih sw.2 (fun u hu => ke u (List.mem_cons_of_mem _ hu))
      have same := adjacentTile (e:=e) (f:=f) reg partn hj (all f (by simp)) sw.1
      subst k
      refine ⟨j,?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl|tail
      · exact hj
      · exact all _ tail

end MISR.Integration.Destination.Native
