module
public import OpenedLift
public import CyclicPacked
@[expose] public section

/-! Apply the local phase check to a destination constructed in all versions.
The check reads only physical links and scans, never old layer offers. -/
namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Ready protectedPairs)
open Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A T : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family A N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {n k q b : ℕ} {mate : Tick → Option Tick} {L : ℕ → Space n mate}
    {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {M : Fin (m k) → Family (s k)} {D : Fin (m k) → Set (Slice (s k))}
    {V W : Fin (m k) → Paths}
    {Y : ℕ → Space (capacity k q b) (priorMate r (change G J r.R u.R))}

variable (h : Bounded G H J K r.R u.R) (src : SourceData r M V L q)
    (rows : NativeRows L M)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y)

/-- Both saved and opened slices are tested. The source path branch has
no cyclic phase test. -/
def pass (h : Bounded G H J K r.R u.R) (rows : NativeRows L M)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y) (v : Fin (m k))
    (w : Word Tick) : Prop :=
  Through (change G J r.R u.R) (M v).path w ∨
    ∃ p, ∃ hp : p ∈ D v, RowChart.sliceWalk (change G J r.R u.R) p w ∧
      (rows v p.1 ((out.outputs v).division.parent p hp)).permitted (fromChange h) w

include src in
theorem passLift (v : Fin (m k)) {w : Word Tick} (hw : pass h rows out v w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L v.val).offer t := by
  rcases hw with plain|⟨p,hp,g,ok⟩
  · obtain ⟨t,c,sw,e⟩ := plain.invert h
    exact ⟨t,c,readsOffers (src.read v) t sw e⟩
  · let a := rows v p.1 ((out.outputs v).division.parent p hp)
    exact a.permittedLift _ ok (a.walk h (W:=p.2) g)

/-- All original singleton offers pass, including opened edges which are
absent from the transported protected pairing. -/
theorem passPair (v : Fin (m k)) (e : Tick × Tick)
    (he : (Y v.val).offer [e]) : pass h rows out v [e] := by
  rcases e with ⟨x,y⟩
  have single (p : Slice (s k)) (hp : p ∈ D v)
      (g : moved (change G J r.R u.R) (piece p) x y) : pass h rows out v [(x,y)] := by
    refine .inr ⟨p,hp,⟨True.intro,?_⟩,(rows v p.1
      ((out.outputs v).division.parent _ hp)).permitted_one _ _⟩
    simpa only [List.mem_singleton,forall_eq] using g
  have pair := ((out.outputs v).exactLayer.exactPairs x y).mp he
  rcases pair with ⟨a,c,hx,hy,path|⟨p,hp,g⟩⟩|⟨_,⟨p,hp,rfl⟩,guarded⟩
  · refine .inl ⟨True.intro,?_⟩
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨a,c,hx,hy,path⟩
  · exact single p hp.1 ⟨a,c,hx,hy,g⟩
  · obtain ⟨_,_,edge⟩ := guarded
    have full := edges_weaken (fun _ hx => hx.1) edge
    rw [edges_transport hp.2.2 h.transfer] at full
    exact single p hp.1 full

def checked (h : Bounded G H J K r.R u.R) (rows : NativeRows L M)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y) : Offers Tick :=
  fun i w => (Y i).offer w ∧ ∃ v : Fin (m k), v.val = i ∧ pass h rows out v w

theorem checkedPair (v : Fin (m k)) (e : Tick × Tick) :
    checked h rows out v.val [e] ↔ (Y v.val).offer [e] :=
  ⟨And.left,fun hw => ⟨hw,v,rfl,passPair h rows out v e hw⟩⟩

include src in
theorem checkedLocalLift :
    LocalLift (m k) (fromChange h).send (oldOffers L) (checked h rows out) := by
  rintro _ _ w _ ⟨_,v,rfl,hw⟩
  exact passLift h src rows out v hw

include src in
theorem checkedInvariant :
    Invariant (m k) (checked h rows out) :=
  (Staggered.transfer src.history (fromChange h).inj (checkedLocalLift h src rows out)).invariant

include src in
theorem concretePath (align : ClockAlignment rows) (v : Fin (m k)) {w : Word Tick}
    (path : (Y v.val).pathOffer w) : pass h rows out v w := by
  let F := change G J r.R u.R
  have ready := readyOfTiling (src.rings v) (src.paired v) (src.sub v)
    (src.away v) (src.tiling v)
  obtain ⟨sw,edges⟩ := (Y v.val).path_read path
  have hw : Through F (active (M v) F (D v)) w := by
    refine ⟨sw,?_⟩
    intro e he
    have pair := edges e he
    exact ((out.outputs v).exactLayer.path _ _).mpr ⟨pair.1,pair.2.1⟩
  rcases splitActive h ready (out.outputs v).division hw with old|⟨p,hp,graph⟩
  · exact .inl old
  · let a := rows v p.1 ((out.outputs v).division.parent _ hp.1)
    exact .inr ⟨p,hp.1,graph,a.allPermitted h (align v _ _)
      (out.outputs v).output.classified (W:=p.2) hp graph⟩

include src out in
theorem destinationPathLift (align : ClockAlignment rows) :
    LocalLift (m k) (fromChange h).send (oldOffers L) (fun j w => (Y j).pathOffer w) := by
  intro j hj w _ path
  exact passLift h src rows out ⟨j,hj⟩ (concretePath h src rows out align ⟨j,hj⟩ path)

/-- Keep the exact row lists and require the physical scan for cyclic
tables. The definition has no effect on primitive path traversals. -/
def rephase (h : Bounded G H J K r.R u.R) (rows : NativeRows L M)
    (out : Simultaneous r u (change G J r.R u.R) M q b D W Y) (i : ℕ) :
    Space (capacity k q b) (priorMate r (change G J r.R u.R)) :=
  { Y i with cyclicWords := fun j w => (Y i).cyclicWords j w ∧
      ∃ v : Fin (m k), v.val = i ∧ pass h rows out v w }

theorem rephasePair (v : Fin (m k)) (e : Tick × Tick) :
    (rephase h rows out v.val).offer [e] ↔ (Y v.val).offer [e] := by
  constructor
  · rintro (nil|path|⟨j,cyc,tab,touch⟩)
    · exact .inl nil
    · exact .inr (.inl path)
    · exact .inr (.inr ⟨j,cyc,tab.imp And.left And.left,touch⟩)
  · intro hw
    have pass1 := passPair h rows out v e hw
    have pass2 := passPair h rows out v e.swap ((Y v.val).reverse hw)
    rcases hw with nil|path|⟨j,cyc,tab,touch⟩
    · exact .inl nil
    · exact .inr (.inl path)
    · exact .inr (.inr ⟨j,cyc,tab.imp (fun a => ⟨a,v,rfl,pass1⟩)
        (fun a => ⟨a,v,rfl,pass2⟩),touch⟩)

include src in
theorem destinationLocalLift (align : ClockAlignment rows) :
    LocalLift (m k) (fromChange h).send (oldOffers L) (oldOffers (rephase h rows out)) := by
  intro j hj w pos hw
  rcases hw with nil|path|⟨_,_,tab,_⟩
  · simp [nil] at pos
  · exact destinationPathLift h src rows out align j hj w pos path
  · rcases tab with ⟨_,v,rfl,hw⟩ | ⟨_,v,rfl,hw⟩
    · exact passLift h src rows out v hw
    · obtain ⟨t,c,ok⟩ := passLift h src rows out v hw
      exact ⟨back t,by simpa only [back_back] using carry_reverse c,(L v.val).reverse ok⟩

include src in
theorem rephasedDestination (align : ClockAlignment rows) :
    let Z := rephase h rows out
    Staggered (Set Cell) ℝ (m k) (oldOffers Z) ∧
    (∀ v : Fin (m k), Owns (Z v.val) (Lax610153.Bands.states u)) ∧
    (∀ v : Fin (m k), ∀ x y, (Z v.val).offer [(x,y)] ↔
      moved (change G J r.R u.R) (protectedPairs (M v)) x y ∨
        ∃ p ∈ openedSet (change G J r.R u.R) (D v), moved (change G J r.R u.R) (piece p) x y) ∧
    Plan.Round.total (m k) Z ≤ 2^(16*m k)*(q+b) ∧
    primitiveRows (m k) Z ≤ 2^(16*m k)*(q+b) :=
  ⟨.transfer src.history (fromChange h).inj (destinationLocalLift h src rows out align),
    out.unique,fun v x y => (rephasePair h rows out v (x,y)).trans
      ((out.outputs v).pairs x y),out.total,out.rows⟩

end MISR.Integration.Destination
