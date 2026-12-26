module
public import CyclicDispatch

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

/-- The scan discards unavailable edges and breaks at split switches.
Any nonempty contiguous factor of an emitted list is available. -/
noncomputable def fragments (T : Transfer P X) (w : Word (Copy P X)) : List (Word (Copy P X)) := by
  classical
  exact splitPath T.send w

def Scanned (T : Transfer P X) (src w : Word (Copy P X)) :=
  w = [] ∨ ∃ p ∈ fragments T src, Factor w p

theorem scanned_iff (T : Transfer P X) (src w : Word (Copy P X)) :
    Scanned T src w ↔ Along T.send src w := by
  classical
  exact (along_iff_split (T:=T.send) (src:=src) (dst:=w)).symm

variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

namespace Book
variable {S : Strip X P X} (D : Book m i S) (E : Events D.K X) (T : Transfer P X)

/-- A path in the broken case is tested in the graph of surviving
edges, with no assumed one-return or old-word condition. -/
def emitted (w : Word (Copy P X)) :=
  (∃ Q, D.opening E Q ∧ Scanned T Q.path w) ∨
  ∃ a, let V := D.piece E T a
       (Intact T.send S V ∧ D.keep T V w) ∨
       (Broken T.send S V ∧ T.walk (D.Arc V) w)

theorem emitted_lift (D : Book m i (G.rows s)) (E : Events D.K X)
    (ok : D.Native G s) {w : Word (Copy P X)} (h : D.emitted E T w) :
    ∃ u, Carries T.send u w ∧ G.offer u := by
  rcases h with ⟨Q,marked,path⟩|⟨a,rest⟩
  · exact D.along_lift T ok Q (D.opening_permits E marked) ((scanned_iff T _ _).mp path)
  · rcases rest with ⟨whole,walk⟩|⟨cut,walk⟩
    · exact D.intact_lift T ok whole walk
    · exact D.broken_lift T ok cut walk

/-- A legal link inside a uniform piece remains available whenever both
of its used ports survive. It need not be a required return. -/
theorem send_single [Std.IsLinearOrder X] (a : X) {e f : Edge P X}
    (arc : D.Arc (D.piece E T a) e) (sent : Sent T.send e f) : D.emitted E T [f] := by
  have walk : T.walk (D.Arc (D.piece E T a)) [f] := by
    refine ⟨True.intro,?_⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨e,arc,sent⟩
  refine .inr ⟨a,?_⟩
  rcases D.piece_uniform E T a with h|h
  · exact .inl ⟨h,walk,.inl (by simp [hits]; split <;> decide)⟩
  · exact .inr ⟨h,walk⟩

theorem marked_link (Q : Run D.system) (op : D.opening E Q)
    {e f : Edge P X} (he : e ∈ Q.path) (sent : Sent T.send e f) :
    D.emitted E T [f] := by
  obtain ⟨x,y,eq⟩ := List.append_of_mem he
  exact .inl ⟨Q,op,(scanned_iff T _ _).mpr
    (along_of_factor True.intro (u:=[e]) ⟨x,y,eq⟩ ⟨sent.1,sent.2,True.intro⟩)⟩

end Book

abbrev Live (G : Layer X P X N mate) :=
  {s : Fin N // (G.rows s).cyclic = true ∧ ∃ t, (G.rows s).dom t}

variable {L : Nat → Layer X P X N mate}

/-- All data precede the transfer. Empty padding carries no obligation. -/
structure Catalog (m : Nat) (L : Nat → Layer X P X N mate) where
  book : ∀ (k : Fin m) (r : Live (L k.val)), Book m k.val ((L k.val).rows r.val)
  stored : ∀ (k : Fin m) (r : Live (L k.val)), (book k r).Native (L k.val) r.val

namespace Catalog
variable (C : Catalog m L) (T : Transfer P X)

abbrev EventsAt := ∀ (k : Fin m) (r : Live (L k.val)), Events (C.book k r).K X

def plain (G : Layer X P X N mate) (T : Transfer P X) (w : Word (Copy P X)) :=
  ∃ s, (G.rows s).cyclic = false ∧ ∃ t, (G.rows s).dom t ∧ ∃ r,
    Scanned T (outward (matchOf mate) ((G.rows s).entry t) (G.rows s).d r) w

variable (E : C.EventsAt)

def result : Offers (Copy P X) := fun j w =>
  w = [] ∨ plain (L j) T w ∨ ∃ hj : j < m,
    ∃ r : Live (L j), (C.book ⟨j,hj⟩ r).emitted (E ⟨j,hj⟩ r) T w

omit [LT X] in
theorem plain_lift {w : Word (Copy P X)} (path : plain G T w) :
    ∃ u, Carries T.send u w ∧ G.offer u := by
  obtain ⟨s,p,t,d,r,h⟩ := path
  obtain ⟨u,⟨x,y,sub⟩,c⟩ := ((scanned_iff T _ _).mp h).factor
  exact ⟨u,c,.inr (.inl ⟨s,p,t,d,r,x,y,sub⟩)⟩

theorem localLift : LocalLift m T.send (oldOffers L) (C.result T E) := by
  intro j _ w pos h
  rcases h with nil|path|⟨hj,r,walk⟩
  · simp [nil] at pos
  · exact plain_lift T path
  · exact (C.book ⟨j,hj⟩ r).emitted_lift T _ (C.stored ⟨j,hj⟩ r) walk

theorem simultaneous {w : Word (Copy P X)} (pos : 0 < w.length)
    (witness : ∃ j, j < m ∧ C.result T E j w) :
    ∃ u, Carries T.send u w ∧ u.length = w.length ∧
      (∀ v, Carries T.send v w → v = u) ∧
      ∀ j, j < m → C.result T E j w → oldOffers L j u :=
  simultaneous_lift_all T.inj (C.localLift T E) pos witness

theorem invariant (hi : Invariant m (oldOffers L)) : Invariant m (C.result T E) :=
  transfer_invariant hi T.inj (C.localLift T E)

end Catalog

end MISR.Walk.Overlay.Cyclic

