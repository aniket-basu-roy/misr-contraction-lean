module
public import EndOrigin

/-! # Physical turns, return charts and the rebuilt layer

A singleton test recovers the entire physical turn graph from any
native book for the same live cyclic table. This lets us prove that
every choice of rebuilt catalog has the same matching and return maps.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] [LT X] {m i N : Nat} {S : Strip X P X}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}

namespace Book

def Reads (D : Book m i S) (W : Word (Copy P X) → Prop) :=
  ∀ w, (∀ e ∈ w, S.touches e.1 ∧ S.touches e.2) → (W w ↔ D.legal w)

theorem same_turn {D D' : Book m i S} {W : Word (Copy P X) → Prop}
    (h : D.Reads W) (h' : D'.Reads W) : D.turn = D'.turn := by
  have sub {A B : Book m i S} (a : A.Reads W) (b : B.Reads W) (e : Edge P X)
      (u : A.turn e) : B.turn e := by
    have leg : A.legal [e] := by
      refine ⟨True.intro,?_,.inl (by simp [hits,A.hot e u])⟩
      intro f m
      obtain rfl := List.mem_singleton.mp m
      exact .inr u
    have touch : ∀ f ∈ [e], S.touches f.1 ∧ S.touches f.2 := by
      intro f m
      rw [List.mem_singleton.mp m]
      have side (z : Copy P X) (hz : z=e.1 ∨ z=e.2) : S.touches z := by
        obtain ⟨x,q,_,d,rfl⟩ := A.ends _ u _ hz
        exact ⟨_,_,S.last_le q,d,rfl⟩
      exact ⟨side _ (.inl rfl),side _ (.inr rfl)⟩
    have edge := ((b _ touch).mp ((a _ touch).mpr leg)).2.1 e (by simp)
    exact edge.resolve_left (fun cold =>
      Bool.false_ne_true ((A.cold _ cold).symm.trans (A.hot _ u)))
  exact funext fun e => propext ⟨sub h h' e,sub h' h e⟩

def Supported (D : Book m i S) (M : Copy P X → Option (Copy P X)) :=
  (∀ p, ∃ F : ReturnMap X, D.Graph F p) ∧ (∀ e, D.turn e → M e.1 = some e.2)

theorem Supported.same {D D' : Book m i S} (h : D.Supported mate)
    (same : D.turn = D'.turn) : D'.Supported mate := by
  unfold Supported Graph
  rw [← same]
  exact h

end Book

namespace Catalog
variable (C : Catalog m L)

def HasMaps := ∀ k r p, ∃ F : ReturnMap X, (C.book k r).Graph F p

def Matched := ∀ k r e, (C.book k r).turn e → mate e.1 = some e.2

theorem from_empty (none : ∀ k : Fin m, Live (L k.val) → False) :
    C.HasMaps ∧ C.Matched :=
  ⟨fun k r => False.elim (none k r),fun k r => False.elim (none k r)⟩

end Catalog
end MISR.Walk.Overlay.Cyclic

namespace MISR.Walk.Overlay.Plan.Round
open Cyclic Marked Opened Lean.Grind
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
    (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
    (old : Catalog m L) (maps : old.HasMaps) (matched : old.Matched)

include h maps matched in
theorem rebuild_support (k : Fin m) (s : Fin M)
    (cycle : ((out k.val).rows s).cyclic = true)
    (live : ∃ t, ((out k.val).rows s).dom t) :
    ∃ D : Book m k.val ((out k.val).rows s),
      D.Reads ((out k.val).cyclicWords s) ∧ D.Supported R.next := by
  obtain ⟨i,rows,words⟩ := (h k).2.2.2.2 s live
  let W := R.table U
  let b := (R.addresses k).get i
  change (out k.val).rows s = (R.emit k W b).parts.strip at rows
  change (out k.val).cyclicWords s = (R.emit k W b).words at words
  rw [rows] at cycle
  generalize b = b' at rows words cycle
  cases b' with
  | inr gap =>
    let q := gap.val.idx
    have cyc : ((L k.val).rows q).cyclic = true := cycle
    obtain ⟨t,dt⟩ := gap.val.live
    have dom : ((L k.val).rows q).dom t := (R.uncut k gap).inside t dt
    obtain ⟨u,eu,wu⟩ := R.cycle_unchanged _ out h k q cyc ⟨t,dom⟩
    let v := (((L k.val).rows q).entry t 0).1
    have rs : (out k.val).rowAt s 0 t v := by
      unfold Layer.rowAt
      rw [rows]
      exact ⟨Nat.zero_le _,dt,rfl⟩
    have ru : (out k.val).rowAt u 0 t v := by
      unfold Layer.rowAt
      rw [eu]
      exact ⟨Nat.zero_le _,dom,rfl⟩
    have same := ((out k.val).row_unique rs ru).1
    rw [same,eu,wu]
    let r : Live (L k.val) := ⟨q,cyc,t,dom⟩
    exact ⟨old.book k r,(old.stored k r).2,maps k r,fun e t => R.old (matched k r e t)⟩
  | inl job =>
    cases job with
    | inr q =>
      have g : (R.op k W (.inr q)).parts.strip.cyclic = false :=
        (R.op k W (.inr q)).parts.flag
      exact False.elim (Bool.false_ne_true (g.symm.trans cycle))
    | inl a =>
      have yes : R.cyclic k (.inl a) = true :=
        (R.op k W (.inl a)).parts.flag.symm.trans cycle
      have single : two (B:=B) k (.inl a) ≠ true := by
        intro bad
        rw [R.double_path k _ bad] at yes
        contradiction
      have ok : (B.pending a.1).InternalAt a.2 k :=
        Classical.byContradiction fun no => single ((double_iff k a).mpr no)
      have row : (out k.val).rows s = R.primitive k a :=
        rows.trans (Parts.build_single (L k.val) _ _ _ _ _ (R.chart k (.inl a))
          (R.region_convex k (.inl a)) (endSlot k (.inl a)) (fun r => R.links k _)
          (R.bridge k (.inl a)) (R.double_path k (.inl a)) single)
      rw [row,words]
      cases u : U a with
      | plain g => exact False.elim (g ⟨k,ok⟩)
      | moving A c ts res eq =>
        refine ⟨R.originBook a A c ts res eq k ok,?_,
          R.origin_graph_either a A c ts res eq k ok,?_⟩
        · exact fun w touch => R.origin_legal a A c ts res eq k ok U u w
            (fun e he => (touch e he).1)
        · rintro e ⟨t,r,b,x,y⟩
          exact R.added ⟨a,t,r,.inl b,x,y⟩

include h maps matched in
/-- The catalogs can be chosen independently of this theorem. A rebuilt
book is forced by its table to have the same physical return graph. -/
theorem after_rebuild_maps (C : Catalog m out) : C.HasMaps ∧ C.Matched := by
  have all (k : Fin m) (s : Live (out k.val)) : (C.book k s).Supported R.next := by
    obtain ⟨D,read,sup⟩ := R.rebuild_support U out h old maps matched k s.val
      s.property.1 s.property.2
    exact sup.same (Book.same_turn read (C.stored k s).2)
  exact ⟨fun k s => (all k s).1,fun k s => (all k s).2⟩

end MISR.Walk.Overlay.Plan.Round

