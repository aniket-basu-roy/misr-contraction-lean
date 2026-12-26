module
public import ReturnRange

/-!
# Independence of the physical addresses from the witnessing version

An overlap gives a complete path with two free ends. All maximizers reach
the same free end. Slot uniqueness in the other version then identifies
the two ways to transport a primitive coordinate into its strip.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
    {H : Pending D m L} {s : Signature m N} {j : Fin m}

theorem trace_at {x : D} (hx : H.cell s x) (k : Fin m) (r : Bool) :
    let S := (L k.val).rows (s k r).1
    let v := H.coordinate k r x hx
    S.dom v ∧ ∃ w : Word (Copy P Y), w.length = span s r k L ∧
      Follows (matchOf mate) (H.pair.tip r x) w ∧
      terminal (matchOf mate) (H.pair.tip r x) w = S.tip (!(s k r).2) v := by
  intro S v
  have own := Classical.choose_spec (H.incident hx k r)
  have start : S.tip (s k r).2 v = H.pair.tip r x := own.2.1
  have live : S.dom v := own.1
  have links := (L k.val).links (s k r).1 v live
  refine ⟨live,outward (matchOf mate) (S.entry v) S.d (s k r).2,outward_length ..,?_⟩
  rw [← start,Strip.tip_eq _ mate,Strip.tip_eq _ mate]
  exact ⟨outward_follows flip_flip links _,outward_terminal flip_flip links _⟩

namespace InternalAt
variable (R : H.InternalAt s j)

theorem crossing {u : U} (hu : H.overlap s j u) (r : Bool) :
    ∃ w : Word (Copy P Y), w.length = span s r j L ∧
       Follows (matchOf mate) (H.pair.tip r (R.addr r u)) w ∧
       terminal (matchOf mate) (H.pair.tip r (R.addr r u)) w =
         H.pair.tip (!r) (R.addr (!r) u) := by
  obtain ⟨_,w,len,walk,last⟩ := trace_at (R.inside hu r) j r
  refine ⟨w,len,walk,?_⟩
  rw [last,R.recover hu r,R.agree hu (!r),R.slot r]
  cases r <;> simp [legAt]

include R in
theorem best_at {x : D} (hx : H.cell s x) (r : Bool) : H.best x r j := by
  obtain ⟨_,_,u,hu⟩ := (H.conflict_iff s j).mp R
  obtain ⟨w,len,walk,last⟩ := R.crossing hu r
  apply (H.best_iff hx r j).mpr
  intro k
  obtain ⟨_,v,lv,wv,_⟩ := trace_at (R.inside hu r) k r
  have free : (matchOf mate).mate
      (terminal (matchOf mate) (H.pair.tip r (R.addr r u)) w) = none := by
    rw [last]
    exact H.free _ (R.inside hu (!r)).1 _
  rw [← lv,← len]
  rcases Nat.le_total v.length w.length with h|h
  · exact h
  · rw [TerminalTrace.stopped_eq walk wv free h]
    exact Nat.le_refl _

/-- Even the empty primitive trace forces coincidence of the other tip. -/
theorem synchronize {u : U} (hu : H.overlap s j u) (r : Bool) {k : Fin m}
    (top : H.best (R.addr r u) r k) :
    s k (!r) = ((s k r).1,!(s k r).2) ∧
    H.coordinate k (!r) (R.addr (!r) u) (R.inside hu (!r)) =
      H.coordinate k r (R.addr r u) (R.inside hu r) := by
  obtain ⟨w,len,walk,last⟩ := R.crossing hu r
  obtain ⟨dom,v,lv,wv,endv⟩ := trace_at (R.inside hu r) k r
  have free : (matchOf mate).mate
      (terminal (matchOf mate) (H.pair.tip r (R.addr r u)) w) = none := by
    rw [last]
    exact H.free _ (R.inside hu (!r)).1 _
  have le : w.length ≤ v.length := by
    rw [len,lv]
    exact (H.best_iff (R.inside hu r) r k).mp top j
  rw [TerminalTrace.stopped_eq walk wv free le] at endv
  exact H.identify_tip (R.inside hu (!r)) k (!r) dom (endv.symm.trans last)

include R in
theorem best_iff_internal {x : D} (hx : H.cell s x) (r : Bool) (k : Fin m) :
    H.best x r k ↔ H.InternalAt s k := by
  refine ⟨fun top => ?_,fun other => other.best_at hx r⟩
  obtain ⟨_,_,u,hu⟩ := (H.conflict_iff s j).mp R
  have hi := (H.ties hx (R.inside hu r) r k).mp top
  obtain ⟨a,b⟩ := R.synchronize hu r hi
  apply (H.internalAt_iff s k).mpr
  cases r
  · change s k true = ((s k false).1,!(s k false).2) at a
    exact ⟨(congrArg Prod.fst a).symm,congrArg Prod.snd a,_,_,R.inside hu false,
      R.inside hu true,b.symm⟩
  · change s k false = ((s k true).1,!(s k true).2) at a
    exact ⟨by rw [a],by rw [a]; simp,_,_,R.inside hu false,R.inside hu true,b⟩

variable {k : Fin m} (T : H.InternalAt s k)

/-- Read the target version's old parameter through the first address. -/
noncomputable def rechart (R : H.InternalAt s j) (k : Fin m) {u : U}
    (hu : H.overlap s j u) : U :=
  H.coordinate k false (R.addr false u) (R.inside hu false)

include T in
theorem rechart_both {u : U} (hu : H.overlap s j u) (r : Bool) :
    H.coordinate k r (R.addr r u) (R.inside hu r) = R.rechart k hu := by
  cases r
  · rfl
  · exact (R.synchronize hu false (T.best_at (R.inside hu false) false)).2

include T in
theorem rechart_mem {u : U} (hu : H.overlap s j u) :
    H.overlap s k (R.rechart k hu) :=
  ⟨⟨_,R.inside hu false,rfl⟩,⟨_,R.inside hu true,R.rechart_both T hu true⟩⟩

theorem rechart_addr {u : U} (hu : H.overlap s j u) (r : Bool) :
    T.addr r (R.rechart k hu) = R.addr r u := by
  rw [← R.rechart_both T hu r,T.addr_of_coordinate r (R.inside hu r)]

theorem rechart_inverse {u : U} (hu : H.overlap s j u) :
    T.rechart j (R.rechart_mem T hu) = u := by
  have eq := R.rechart_addr T hu false
  exact (coordinate_congr j false (T.inside (R.rechart_mem T hu) false)
    (R.inside hu false) eq).trans (R.recover hu false)

/-- The two ends need not be at the same address. When both return
coordinates lie in the overlap, the original relation is independent of
which witnessing version was used. -/
theorem rechart_return {u v : U} (hu : H.overlap s j u) (hv : H.overlap s j v) (r : Bool) :
    T.rho r (R.rechart k hu) = R.rechart k hv ↔ R.rho r u = v := by
  rw [T.rho_iff r (at_leg (R.rechart_mem T hu) _) (at_leg (R.rechart_mem T hv) _),
      R.rechart_addr T hu r,R.rechart_addr T hv (!r)]
  exact (R.rho_iff r (at_leg hu r) (at_leg hv (!r))).symm

end InternalAt
end MISR.Walk.Overlay.Pending
