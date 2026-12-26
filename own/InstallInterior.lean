module
public import DecisionTests

/-!
# The interior operation of an initial atom in one version

The operation in a maximizing version takes the full first reservation,
even if the pending partner of a reserved end was discarded.  It also
covers the entire second reservation.  In a shorter version the single
join takes the intersection in the original pending parameter.  These
claims include every auxiliary point, with no membership test against
the list of actual pairs.
-/
@[expose] public section
namespace MISR.Walk.Marked.Treatment
open Overlay Lean.Grind

variable {X P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    (D : Treatment H s) (c : Complete X) (res : Fin m)
    {r : Bool} {t : X} {k : Fin m} {z : Copy P X}

theorem reserve_convex (r : Bool) :
    ConvexI ((D.localBatch c res).reserve r) := by
  cases D with
  | plain _ => exact fun _ _ _ h => False.elim h
  | returning j A ts =>
    intro x y z hx hz xy yz
    obtain ⟨ax,ux⟩ := hx
    obtain ⟨az,uz⟩ := hz
    have ay := H.cell_convex s ax az xy yz
    refine ⟨ay,?_⟩
    rcases H.coordinate_order s j r with up|dn
    · exact A.U_convex c ts res ux uz (up x y ax ay xy) (up y z ay az yz)
    · exact A.U_convex c ts res uz ux (dn y z ay az yz) (dn x y ax ay xy)

theorem joint_convex :
    ConvexI (fun t => ∀ r, (D.localBatch c res).reserve r t) := by
  intro x y z hx hz xy yz r
  exact D.reserve_convex c res r (hx r) (hz r) xy yz

theorem full_of_reserve (h : (D.localBatch c res).reserve r t) : H.FullLegs := by
  cases D with
  | plain _ => exact False.elim h
  | returning j A ts => exact A.full

theorem internal_of_reserve (h : (D.localBatch c res).reserve r t) :
    H.Internal s := by
  obtain ⟨a,j,u,b,v,y,_,d,f,g,e,i⟩ := (D.localBatch c res).closed r t h
  exact ⟨j,v,u,b,r,!r,t,y,f,g,a,d,e,i⟩

theorem best_iff_internal (h : (D.localBatch c res).reserve r t) (k : Fin m) :
    H.best t r k ↔ H.InternalAt s k := by
  obtain ⟨_,R⟩ := D.internal_of_reserve c res h
  exact R.best_iff_internal ((D.localBatch c res).closed r t h).1 r k

/-- The least maximizing index at either end when reservations are nonempty. -/
noncomputable def omitIndex (_D : Treatment H s) (q : Fin m) : Fin m :=
  (first_max (Nat.zero_lt_of_lt q.isLt) (fun i => span s false i L)).choose

theorem omit_internal (h : (D.localBatch c res).reserve r t) :
    H.InternalAt s (D.omitIndex res) := by
  obtain ⟨_,R⟩ := D.internal_of_reserve c res h
  have ht := ((D.localBatch c res).closed r t h).1
  exact (R.best_iff_internal ht false _).mp ((H.best_iff ht false _).mpr
    (first_max (Nat.zero_lt_of_lt res.isLt) (fun i => span s false i L)).choose_spec.1)

theorem omit_spec (h : (D.localBatch c res).reserve r t) :
    H.best t r (D.omitIndex res) ∧ ∀ k, H.best t r k → D.omitIndex res ≤ k := by
  have ht := ((D.localBatch c res).closed r t h).1
  have win := D.omit_internal c res h
  refine ⟨win.best_at ht r,?_⟩
  intro k hk
  have g := ((D.best_iff_internal c res h k).mp hk).best_at ht false
  exact (first_max (Nat.zero_lt_of_lt res.isLt) (fun i => span s false i L)).choose_spec.2
    k (Nat.le_antisymm ((H.best_iff ht false _).mp (win.best_at ht false) k)
      ((H.best_iff ht false k).mp g _))

/-- Each reserved slot in a maximizing version has the other reservation
at the far end of the same primitive path.  Applying this with either
choice of r handles discarded partners on both sides. -/
theorem max_across (hk : H.InternalAt s k) (h : (D.localBatch c res).reserve r t) :
    ∃ y, (D.localBatch c res).reserve (!r) y ∧
      (L k.val).Across (H.pair.tip r t) (H.pair.tip (!r) y) := by
  obtain ⟨a,j,u,b,v,y,hy,d,f,g,e,i⟩ := (D.localBatch c res).closed r t h
  have old : (L j.val).Across (H.pair.tip r t) (H.pair.tip (!r) y) :=
    ⟨v,u,b,f,g,e,i⟩
  obtain ⟨w,hw,fw,ew⟩ := old.word
  obtain ⟨q,hq,fq,upper⟩ := hk.best_at a r
  let Sch := (L k.val).rows (s k r).1
  obtain ⟨path,x,hx,ex⟩ := a.2 k r
  have ac : (L k.val).Across (H.pair.tip r t) (Sch.tip (!(s k r).2) x) :=
    ⟨_,x,_,path,hx,ex,rfl⟩
  obtain ⟨p,fp,ep,bound⟩ := ac.attains
  have le := Nat.le_trans (upper j.val j.isLt w hw fw) (bound q hq fq)
  have eq := TerminalTrace.stopped_eq fw fp (by rw [ew]; exact H.free _ d.1 _) le
  rw [eq,ew] at ep
  exact ⟨y,hy,ep.symm ▸ ac⟩

/-- A strict prefix cannot reach any globally free terminal. -/
theorem short_no_free (hk : ¬ H.InternalAt s k) (h : (D.localBatch c res).reserve r t)
    (cross : (L k.val).Across (H.pair.tip r t) z) : mate z ≠ none := by
  intro free
  obtain ⟨a,j,u,b,v,y,_,d,f,g,e,i⟩ := (D.localBatch c res).closed r t h
  have old : (L j.val).Across (H.pair.tip r t) (H.pair.tip (!r) y) :=
    ⟨v,u,b,f,g,e,i⟩
  have eq := cross.unique old free (H.free _ d.1 _)
  obtain ⟨p,w,l,safe,hw,hx,hz⟩ := cross
  exact hk ⟨p,w,l,r,!r,t,y,safe,hw,a,d,hx,hz.trans eq⟩

end MISR.Walk.Marked.Treatment

