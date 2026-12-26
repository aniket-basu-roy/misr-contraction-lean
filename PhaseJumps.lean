module
public import PhaseIntervals
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone zone_mono)
namespace Mount
variable {m n s i : ℕ} {T : Physical} {D : Book m i T} (H : Mount D) (q : Phase D)

theorem reverseAuth {e : Tick × Tick} (h : Authorized D e) : Authorized D e.swap := by
  obtain ⟨Q,perm,mem⟩ := h
  refine ⟨Q.flip,perm,?_⟩
  rw [Q.flip_path,back,List.mem_map]
  exact ⟨_,List.mem_reverse.mpr mem,rfl⟩

include H in
theorem direct {x y : ℝ} {l r : ℕ}
    (hl : l < D.system.width q.b) (hr : r < D.system.width q.b)
    (hx : (D.system.grid q.b).Own l x) (hy : (D.system.grid q.b).Own r y)
    (left : zone (D.system.family q.b).size q.k l = q.z)
    (right : zone (D.system.family q.b).size q.k r = q.z)
    (turn : D.turn (D.system.pin q.b true x,D.system.pin q.b false y)) :
    Authorized D (D.system.pin q.b true x,D.system.pin q.b false y) := by
  have step := H.link _ _ _ _ _ hl hr hx hy turn
  obtain ⟨u,seed,eq⟩ := H.seeds _ _ _ hx
  have hop := ((D.system.grid q.b).own_step l _).mpr hx
  rw [step] at hop
  obtain rfl := (D.system.grid q.b).owner_unique hop hy
  let Q : Run D.system := ⟨q.b,u,seed,l,l+1,Nat.le_succ _,hr,false⟩
  have j : Q.jump 0 = (D.system.pin q.b true x,D.system.pin q.b false y) := by
    change (D.system.pin q.b true ((D.system.grid q.b).orbit u l),
      D.system.pin q.b false ((D.system.grid q.b).orbit u (l+1))) = _
    rw [Grid.orbit,eq,step]
  refine ⟨Q,⟨q.k,q.valid,q.who,q.enabled,left.trans right.symm⟩,?_⟩
  rw [Run.path,show Q.n = 1 by change l+1-l = 1; omega,Opened.chain]
  exact List.mem_append_right _ (List.mem_cons.mpr (.inl j.symm))

theorem turnAuth {t v : ℝ} (ht : H.Own q t) (hv : H.Own q v)
    (turn : D.turn (T.tip true t,T.tip false v)) :
    Authorized D (T.tip true t,T.tip false v) := by
  obtain ⟨x,l,hl,hx,el,rfl⟩ := ht
  obtain ⟨y,r,hr,hy,er,rfl⟩ := hv
  rw [H.atPin q hl hx true,H.atPin q hr hy false] at turn ⊢
  cases h : H.side q.b with
  | false =>
    rw [h] at turn
    exact H.direct q hl hr hx hy el er turn
  | true =>
    rw [h] at turn
    exact reverseAuth (H.direct q hr hl hy hx er el (D.unturn _ turn))

theorem rowAuth {t : ℝ} (ht : H.Own q t) {j : ℕ} (hj : j < T.d) :
    Authorized D (flip (T.entry t j),T.entry t (j+1)) := by
  obtain ⟨x,l,hl,hx,_,rfl⟩ := ht
  obtain ⟨Q,perm,g⟩ := (H.part0 q hl hx (H.side q.b)).2.2
  refine ⟨Q,perm,?_⟩
  rw [← g,show legAt (H.side q.b) (H.side q.b) = false by cases H.side q.b <;> rfl]
  change _ ∈ rowWord (matchOf H.paired) _ _
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

variable {mate : Tick → Option Tick} {L : Space n mate} {p : Slice s} {a : RowChart m i L p.1}
    (M : Mount a.book)

theorem rightTip {x : Tick} (h : x ∈ p.1.base) :
    (L.rows a.slot).tip true (a.coord x) = p.1.row (L.rows a.slot).d x := by
  change flip ((L.rows a.slot).entry (a.coord x) (L.rows a.slot).d) = _
  rw [a.row x h _ (by have := a.len; omega)]
  exact twice _

theorem leftTip {x : Tick} (h : x ∈ p.1.base) :
    (L.rows a.slot).tip false (a.coord x) = other (p.1.row 0 x) :=
  a.row x h 0 (by have := a.len; omega)

theorem regionArc (reg : Regular p.1) (b : Phase a.book) {V : Set ℝ}
    (sub : V ⊆ M.region (p:=p) b) {x y : Tick} (e : arc p.1 (part p.1 V) x y) :
    Authorized a.book (x,y) := by
  obtain ⟨v,hv,l,hl,w,hw,r,hr,st,rfl,rfl⟩ := e
  have u := ((M.region_iff (p:=p) reg hv.1 b).mp (sub hv.2)).2
  have v' := ((M.region_iff (p:=p) reg hw.1 b).mp (sub hw.2)).2
  have len := a.len
  rcases st with ⟨lt,eq,rfl⟩|⟨last,eq,rfl⟩
  · subst w
    have g := M.rowAuth b u (j:=l) (by omega)
    rw [a.row v hv.1 l hl,a.row v hv.1 _ hr,show flip (other (p.1.row l v)) = _ from
      twice (p.1.row l v)] at g
    exact g
  · have el : l = (L.rows a.slot).d := by omega
    subst l
    rw [← rightTip (p:=p) (a:=a) hv.1,← leftTip (p:=p) (a:=a) hw.1]
    apply M.turnAuth b u v'
    rw [rightTip (p:=p) (a:=a) hv.1,leftTip (p:=p) (a:=a) hw.1]
    exact a.turn v hv.1 w hw.1 eq

end Mount
end MISR.Integration.Destination.Native
