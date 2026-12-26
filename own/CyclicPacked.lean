module
public import CyclicResult

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

variable {T : Transfer P X} {u w v : Word (Copy P X)}

theorem scan_factor (f : Factor w v) (h : Scanned T u v) : Scanned T u w := by
  rw [scanned_iff] at h ⊢
  obtain ⟨x,y,eq⟩ := f
  subst v
  obtain ⟨a,⟨l,r,fac⟩,c⟩ := h.factor
  obtain ⟨b,d,eq,_,ct⟩ := c.split_target
  obtain ⟨g,z,eq',mid,_⟩ := ct.split_target
  exact along_of_factor (switches_take _ _ (switches_drop _ _ h.1))
    ⟨l++b,z++r,by simp only [fac,eq,eq',List.append_assoc]⟩ mid

theorem carry_reverse {C : Type} {t : C → Option C} {a b : Word C}
    (h : Carries t a b) : Carries t (back a) (back b) := by
  have snoc : ∀ (x y : Word C) (e f : C × C), Carries t x y →
      t e.1 = some f.1 → t e.2 = some f.2 → Carries t (x++[e]) (y++[f]) := by
    intro x
    induction x with
    | nil =>
      intro y e f c p q
      cases y
      · exact ⟨p,q,True.intro⟩
      · contradiction
    | cons g x ih =>
      intro y e f c p q
      cases y with
      | nil => contradiction
      | cons s y => exact ⟨c.1,c.2.1,ih y e f c.2.2 p q⟩
  induction a generalizing b with
  | nil => cases b <;> first | exact True.intro | contradiction
  | cons e a ih =>
    cases b with
    | nil => contradiction
    | cons f b =>
      simpa only [back,List.reverse_cons,List.map_append,List.map_cons,List.map_nil] using
        snoc (back a) (back b) e.swap f.swap (ih h.2.2) h.2.1 h.1

variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

namespace Catalog
variable {L : Nat → Layer X P X N mate} (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)

/-- Provenance of one *complete forward fiber*, tested on the target
rows. A broken-piece list needs only the incidence of each edge.
Rows without any links include singleton fillers and split ends. -/
def produced (k : Fin m) (p : Word (Copy P X)) :=
  p = [] ∨ plain (L k.val) T p ∨ ∃ r : Live (L k.val),
    let D := C.book k r
    let O := E k r
    (∃ Q, D.opening O Q ∧ Scanned T Q.path p) ∨
    ∃ a, let V := D.piece O T a
         Broken T.send ((L k.val).rows r.val) V ∧ ∀ f ∈ p, T.image (D.Arc V) f

theorem subpath (k : Fin m) (pos : 0 < w.length) (sw : Switches flip w)
    (h : C.produced T E k v) (sub : Factor w v) : C.result T E k.val w := by
  rcases h with nil|⟨s,p,t,d,r,walk⟩|⟨l,h⟩
  · obtain ⟨x,y,eq⟩ := sub
    rw [eq] at nil
    simp at nil
    simp [nil.2.1] at pos
  · exact .inr (.inl ⟨s,p,t,d,r,scan_factor sub walk⟩)
  · refine .inr (.inr ⟨k.isLt,l,?_⟩)
    rcases h with ⟨Q,op,scan⟩|⟨a,cut,edges⟩
    · exact .inl ⟨Q,op,scan_factor sub scan⟩
    · refine .inr ⟨a,.inr ⟨cut,sw,?_⟩⟩
      intro f hf
      obtain ⟨x,y,eq⟩ := sub
      exact edges f (by rw [eq]; simp [hf])

variable {M : Nat} {next : Copy P X → Option (Copy P X)}
    (out : Nat → Layer X P X M next)

/-- Storage interface. It refers only to forward lists, individual
link images on broken pieces, and the tables stored on intact pieces.
No condition quantifies over arbitrary lifted target offers. -/
structure Packed : Prop where
  paths : ∀ k : Fin m, ∀ s, ((out k.val).rows s).cyclic = false →
    ∀ t, ((out k.val).rows s).dom t →
    C.produced T E k (rowWord (matchOf next) (((out k.val).rows s).entry t) ((out k.val).rows s).d)
  cycles : ∀ k : Fin m, ∀ s : Live (out k.val),
    ∃ (r : Live (L k.val)) (a : X),
      let D := C.book k r
      let V := D.piece (E k r) T a
      Intact T.send ((L k.val).rows r.val) V ∧ (out k.val).cyclicWords s.val = D.keep T V

theorem packed_lift (storage : C.Packed T E out) :
    LocalLift m T.send (oldOffers L) (oldOffers out) := by
  intro j hj w pos hw
  let k : Fin m := ⟨j,hj⟩
  have read : C.result T E j w ∨ C.result T E j (back w) := by
    rcases hw with nil|path|⟨s,cyc,tab,touch⟩
    · simp [nil] at pos
    · have sw := ((out j).path_read path).1
      obtain ⟨s,p,t,d,r,x,y,eq⟩ := path
      have emit := storage.paths k s p t d
      cases r
      · exact .inl (C.subpath T E k pos sw emit ⟨x,y,eq⟩)
      · have rev := congrArg back eq
        rw [outward,ite_eq_left rfl,back_back] at rev
        refine .inr (C.subpath T E k (by rwa [back_length]) (switches_back flip_flip sw)
          emit ⟨back y,back x,?_⟩)
        simpa [back] using rev
    · have live : ∃ t, ((out j).rows s).dom t := by
        cases w with
        | nil => contradiction
        | cons e w =>
          obtain ⟨_,t,_,ht,_⟩ := (touch e (by simp)).1
          exact ⟨t,ht⟩
      obtain ⟨r,a,all,eq⟩ := storage.cycles k ⟨s,cyc,live⟩
      change (out j).cyclicWords s = _ at eq
      rw [eq] at tab
      exact tab.imp (fun h => .inr (.inr ⟨hj,r,.inr ⟨a,.inl ⟨all,h⟩⟩⟩))
        (fun h => .inr (.inr ⟨hj,r,.inr ⟨a,.inl ⟨all,h⟩⟩⟩))
  rcases read with p|q
  · exact C.localLift T E j hj w pos p
  · obtain ⟨u,c,h⟩ := C.localLift T E j hj (back w) (by rwa [back_length]) q
    exact ⟨back u,by simpa only [back_back] using carry_reverse c,(L j).reverse h⟩

end Catalog

end MISR.Walk.Overlay.Cyclic

