module
public import EndMate

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
open EndFiber EndMissing
variable [LE X] [LT X] {N m : Nat} {mate next : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {T : Transfer P X} {C : Catalog m L}
    {E : C.EventsAt} {k : Fin m}

namespace Catalog

variable [Std.IsLinearOrder X] {p : List (C.Request T E k)} {M : Nat}
    {A : Layer X P X M next}

theorem EndOutput.positive (H : EndOutput p A) {w : Word (Copy P X)}
    (pos : 0 < w.length) (off : A.offer w) :
    ∃ J ∈ p, T.walk (J.book.Arc J.region) w ∧ hits (T.painted J.book.F) w ≤ 1 := by
  rcases off with rfl|path|⟨i,cyc,_,touch⟩
  · contradiction
  · exact H.walk path
  · cases w with
    | nil => contradiction
    | cons e w =>
      obtain ⟨_,t,_,live,_⟩ := (touch e (by simp)).1
      have := H.path i ⟨t,live⟩
      rw [cyc] at this
      contradiction

omit [Std.IsLinearOrder X] in
/-- No marked-pair condition. Every surviving return in the full
restriction is used as an actual output adjacency. -/
theorem EndOutput.turn (H : EndOutput p A) {J : C.Request T E k} (h : J ∈ p)
    {e f : Edge P X} (old : J.book.turn e) (inV : J.book.Arc J.region e)
    (sent : Sent T.send e f) : A.Primitive f.1 f.2 :=
  (H.edges _ _).mpr ⟨J,h,.inr ⟨e,⟨old,inV⟩,sent⟩⟩

/-- A complete output layer for the requested end pieces. The ambient
matching is obtained by inverting used copies and pushing their mates. -/
theorem transfer_ends (maps : C.HasMaps) (matched : C.Matched)
    (jobs : ∀ k, List (C.Request T E k))
    (distinct : ∀ k, ((jobs k).map Request.key).Nodup) :
    ∃ M, ∃ out : Nat → Layer X P X M (T.carried mate),
      (∀ k : Fin m, EndOutput (jobs k) (out k.val)) ∧ C.Packed T E out ∧
      LocalLift m T.send (oldOffers L) (oldOffers out) ∧
      (∀ w, 0 < w.length → (∃ i, i < m ∧ oldOffers out i w) →
        ∃ u, Carries T.send u w ∧ u.length = w.length ∧
        (∀ v, Carries T.send v w → v = u) ∧
        ∀ i, i < m → oldOffers out i w → oldOffers L i u) ∧
      (Invariant m (oldOffers L) → Invariant m (oldOffers out)) := by
  obtain ⟨M,out,h,g,l⟩ := assemble_ends maps matched (T.carries_mate mate) jobs distinct
  exact ⟨M,out,h,g,l,fun _ => simultaneous_lift_all T.inj l,fun a => transfer_invariant a T.inj l⟩

end Catalog

end MISR.Walk.Overlay.Cyclic

namespace MISR.Walk.Overlay.Plan.Round
open Cyclic Marked Opened Lean.Grind
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
    (U : Displays B)

/-- The rebuilding round supplies the return charts and physical
matching before the transfer and piece enumeration are chosen. -/
theorem rebuild_ends (old : Catalog m L) (maps : old.HasMaps) (matched : old.Matched)
    (hi : Invariant m (oldOffers L)) :
    ∃ M, ∃ out : Nat → Layer X P X M R.next, ∃ C : Catalog m out,
      R.Installed (R.table U) out ∧ Invariant m (oldOffers out) ∧
      C.HasMaps ∧ C.Matched ∧
      ∀ (T : Transfer P X) (E : C.EventsAt) (jobs : ∀ k, List (C.Request T E k)),
        (∀ k, ((jobs k).map Catalog.Request.key).Nodup) →
        ∃ n, ∃ dst : Nat → Layer X P X n (T.carried R.next),
          (∀ k : Fin m, Catalog.EndOutput (jobs k) (dst k.val)) ∧
          C.Packed T E dst ∧ LocalLift m T.send (oldOffers out) (oldOffers dst) ∧
          Invariant m (oldOffers dst) := by
  obtain ⟨M,out,h⟩ := R.install (R.table U)
  obtain ⟨C⟩ := R.after_rebuild U out h.1 old
  have ih := R.simultaneous U out h.1 hi
  obtain ⟨g,u⟩ := R.after_rebuild_maps U out h.1 old maps matched C
  refine ⟨M,out,C,h,ih,g,u,?_⟩
  intro T E jobs nd
  obtain ⟨n,dst,a,b,c,_,f⟩ := Catalog.transfer_ends g u jobs nd
  exact ⟨n,dst,a,b,c,f ih⟩

end MISR.Walk.Overlay.Plan.Round

