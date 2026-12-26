module
public import CutDestination
@[expose] public section

namespace MISR.Walk.Opened.Run
variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : System X C K m A M F}

theorem singleJump (R : Run S) {e : C × C} (mem : e ∈ R.path) (hot : F e = true) :
    ∃ j < R.n, e = R.jump j := by
  have cold (j : ℕ) (hj : j ≤ R.n) (he : e ∈ R.part j) : False := by
    have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨he,hot⟩)
    rw [Phase.filter_hits,(R.data j hj).2.1] at pos
    exact Nat.lt_irrefl _ pos
  have rel (l d : ℕ) (h : l+d ≤ R.n) (g : e ∈ chain R.part R.jump l d) :
      ∃ j < R.n, e = R.jump j := by
    induction d generalizing l with
    | zero => exact (cold l (by omega) g).elim
    | succ d ih =>
      rw [chain,List.mem_append,List.mem_cons] at g
      rcases g with a|a|a
      · exact (cold l (by omega) a).elim
      · exact ⟨l,by omega,a⟩
      · exact ih (l+1) (by omega) a
  exact rel 0 R.n (by omega) mem

/-- A single common turn already fixes the birth block, even on
unpermitted runs. The jump can be traversed in opposite directions. -/
theorem turnBlock (R T : Run S) {e : C × C} (hot : F e = true)
    (r : e ∈ R.path) (t : e ∈ T.path ∨ e.swap ∈ T.path)
    (sw : F e.swap = F e) : R.b = T.b := by
  obtain ⟨i,hi,a⟩ := R.singleJump r hot
  rcases t with f|f
  · obtain ⟨j,hj,b⟩ := T.singleJump f hot
    exact (S.unique _ _ _ _ _ _ _ _ (R.valid (j:=i) (by omega))
      (T.valid (j:=j) (by omega)) (R.owned _) (T.owned _)
      (congrArg Prod.fst (a.symm.trans b))).1
  · obtain ⟨j,hj,b⟩ := T.singleJump f (sw.trans hot)
    have g : (R.jump i).1 = (T.jump j).2 := (congrArg Prod.fst a.symm).trans (congrArg Prod.snd b)
    exact (S.unique _ _ _ _ _ _ _ _ (R.valid (j:=i) (by omega))
      (T.valid (j:=j+1) (by omega)) (R.owned _) (T.owned _) g).1

end MISR.Walk.Opened.Run

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1} {x y : Tick}

theorem Origin.uniqueBlock (o z : Origin p a) (edge : piece p x y)
    (hot : a.book.F (x,y) = true) : o.b = z.b := by
  have occurs (u : Origin p a) : ∃ Q : Opened.Run a.book.system, Q.b = u.b ∧ (x,y) ∈ Q.path := by
    obtain ⟨Q,eq,l,place⟩ := u.locate (x,y) edge
    obtain ⟨tail,r,_⟩ := u.advance (x,y) edge
    exact ⟨Q,eq,by simp [place,r]⟩
  obtain ⟨R,r,hr⟩ := occurs o
  obtain ⟨T,t,ht⟩ := occurs z
  exact r.symm.trans ((R.turnBlock T hot hr (.inl ht) (a.book.fswap _)).trans t)

end MISR.Integration.Destination.Native
