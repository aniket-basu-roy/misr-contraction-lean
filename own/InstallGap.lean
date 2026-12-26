module
public import DecisionTests

/-! # Whole complementary intervals of old strips

A parameter outside all removed intervals is indexed by its old strip
and the number of removals on that strip which have already started.
A removal has started precisely when some member precedes or equals
the parameter. No minimum, density, orientation or endpoint hypothesis
is needed. Empty old strips do not contribute to the bound.
-/
@[expose] public section
namespace MISR.Walk.Overlay

open scoped Classical

structure GapSlice (X : Type) [LE X] (N : Nat) where
  idx : Fin N
  dom : X → Prop
  convex : ConvexI dom
  live : ∃ x, dom x

variable {N : Nat} {X A : Type}

noncomputable def liveIndices (s : Fin N → X → Prop) :=
  (List.finRange N).filter (fun i => decide (∃ x, s i x))

noncomputable def liveCount (s : Fin N → X → Prop) : Nat :=
  (liveIndices s).length

theorem mem_liveIndices (s : Fin N → X → Prop) (i : Fin N) :
    i ∈ liveIndices s ↔ ∃ x, s i x := by
  simp [liveIndices,List.mem_finRange]

theorem liveCount_le (s : Fin N → X → Prop) : liveCount s ≤ N :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_finRange)

namespace GapSlice

def localList (location : A → Fin N) (i : Fin N) (l : List A) :=
  l.filter fun a => decide (location a = i)

theorem localMem {location : A → Fin N} {i : Fin N} {l : List A} {a : A} :
    a ∈ localList location i l ↔ a ∈ l ∧ location a = i := by
  simp [localList]

/-- One candidate for each live strip, plus one per removal. -/
noncomputable def tickets (s : Fin N → X → Prop) (location : A → Fin N) :
    List A → List (Fin N × Nat)
  | [] => (liveIndices s).map fun i => (i,0)
  | a :: l => (location a,(localList location (location a) l).length + 1) ::
      tickets s location l

theorem tickets_length (s : Fin N → X → Prop) (location : A → Fin N) (l : List A) :
    (tickets s location l).length = liveCount s + l.length := by
  induction l with
  | nil => simp [tickets,liveCount]
  | cons a l ih => rw [tickets,List.length_cons,ih,List.length_cons]; omega

theorem tickets_complete (s : Fin N → X → Prop) (location : A → Fin N) (l : List A)
    (i : Fin N) (live : ∃ x, s i x) (k : Nat) (h : k ≤ (localList location i l).length) :
    (i,k) ∈ tickets s location l := by
  induction l with
  | nil =>
    have e : k = 0 := Nat.eq_zero_of_le_zero h
    exact List.mem_map.mpr ⟨i,(mem_liveIndices s i).mpr live,by rw [e]⟩
  | cons a l ih =>
    rw [tickets,List.mem_cons]
    by_cases eq : location a = i
    · rw [eq]
      simp only [localList,List.filter_cons,eq,decide_true,ite_true,List.length_cons] at h
      by_cases same : k = (localList location i l).length + 1
      · exact Or.inl (congrArg (fun n => (i,n)) same)
      · apply Or.inr
        apply ih
        unfold localList at same ⊢
        omega
    · apply Or.inr
      apply ih
      simpa only [localList,List.filter_cons,decide_eq_true_eq,ite_eq_right eq] using h

variable [LE X] [Std.IsLinearOrder X]

def untouched (s : Fin N → X → Prop) (l : List A) (location : A → Fin N)
    (I : A → X → Prop) (i : Fin N) (x : X) :=
  s i x ∧ ¬ ∃ a ∈ l, location a = i ∧ I a x

noncomputable def passed (I : A → X → Prop) (iList : List A) (x : X) :=
  iList.filter fun a => decide (∃ y, I a y ∧ y ≤ x)

omit [Std.IsLinearOrder X] in
theorem passed_mem {I : A → X → Prop} {iList : List A} {x : X} {a : A} :
    a ∈ passed I iList x ↔ a ∈ iList ∧ ∃ y, I a y ∧ y ≤ x := by
  simp [passed]

theorem passed_sub (I : A → X → Prop) (iList : List A) {x y : X} (xy : x ≤ y) :
    (passed I iList x).Sublist (passed I iList y) := by
  let f := fun (u : X) (a : A) => decide (∃ t, I a t ∧ t ≤ u)
  have eq : (fun a => f x a && f y a) = f x := by
    funext a
    by_cases hx : ∃ t, I a t ∧ t ≤ x
    · obtain ⟨t,ht,tx⟩ := hx
      have hy : ∃ t, I a t ∧ t ≤ y := ⟨_,ht,Std.le_trans tx xy⟩
      simp [f,hy]
    · simp [f,hx]
  have h := List.filter_sublist (p:=f x) (l:=iList.filter (f y))
  rw [List.filter_filter,eq] at h
  exact h

def fiber (s : Fin N → X → Prop) (l : List A) (location : A → Fin N)
    (I : A → X → Prop) (w : Fin N × Nat) (x : X) :=
  untouched s l location I w.1 x ∧
  (passed I (localList location w.1 l) x).length = w.2

theorem fiber_convex (s : Fin N → X → Prop) (sc : ∀ i, ConvexI (s i)) (l : List A)
    (location : A → Fin N) (I : A → X → Prop) (ic : ∀ a ∈ l, ConvexI (I a))
    (w : Fin N × Nat) : ConvexI (fiber s l location I w) := by
  rintro x y z ⟨⟨sx,nx⟩,rx⟩ ⟨⟨sz,_⟩,rz⟩ xy yz
  let b := localList location w.1 l
  have left := passed_sub I b xy
  have right := passed_sub I b yz
  have same := (left.trans right).eq_of_length (rx.trans rz.symm)
  refine ⟨⟨sc _ sx sz xy yz,?_⟩,Nat.le_antisymm
    (Nat.le_trans right.length_le (Nat.le_of_eq rz))
    (Nat.le_trans (Nat.le_of_eq rx.symm) left.length_le)⟩
  rintro ⟨a,ha,loc,ay⟩
  have az : a ∈ passed I b z := passed_mem.mpr ⟨localMem.mpr ⟨ha,loc⟩,y,ay,yz⟩
  rw [← same] at az
  obtain ⟨_,t,ht,tx⟩ := passed_mem.mp az
  exact nx ⟨a,ha,loc,ic a ha ht ay tx xy⟩

omit [Std.IsLinearOrder X] in
theorem ext {z w : GapSlice X N} (e : z.idx = w.idx) (f : z.dom = w.dom) : z = w := by
  cases z
  cases w
  cases e
  cases f
  rfl

end GapSlice
open GapSlice

variable [LE X] [Std.IsLinearOrder X]

/-- Deleting any list of convex subdomains leaves at most one more
nonempty interval per deletion, summed over the live original lists.
The pieces are unique on every surviving coordinate, without a filter
for actually used pairs. -/
theorem gap_cover (s : Fin N → X → Prop) (sc : ∀ i, ConvexI (s i))
    (l : List A) (location : A → Fin N) (I : A → X → Prop)
    (ic : ∀ a ∈ l, ConvexI (I a)) :
    ∃ g : List (GapSlice X N), g.Nodup ∧ g.length ≤ liveCount s + l.length ∧
      (∀ i x, (∃ z ∈ g, z.idx = i ∧ z.dom x) ↔ s i x ∧ ¬ ∃ a ∈ l, location a = i ∧ I a x) ∧
      (∀ z ∈ g, ∀ w ∈ g, z.idx = w.idx → ∀ x, z.dom x → w.dom x → z = w) ∧
      (∀ z ∈ g, (∀ x, ¬ ∃ a ∈ l, location a = z.idx ∧ I a x) → z.dom = s z.idx) := by
  let D := fiber s l location I
  let emit := fun w : Fin N × Nat =>
    if h : ∃ x, D w x then
      some (⟨w.1,D w,fiber_convex s sc l location I ic w,h⟩ : GapSlice X N)
    else none
  let ts := tickets s location l
  obtain ⟨g,nd,cap,mem⟩ := Marked.trim (ts.filterMap emit)
  have shape (z : GapSlice X N) (hz : z ∈ g) : ∃ k, z.dom = D (z.idx,k) := by
    obtain ⟨w,_,e⟩ := List.mem_filterMap.mp ((mem z).mp hz)
    unfold emit at e
    split at e
    · cases e
      exact ⟨w.2,rfl⟩
    · contradiction
  refine ⟨g,nd,Nat.le_trans cap (Nat.le_trans (List.length_filterMap_le emit ts)
    (Nat.le_of_eq (tickets_length s location l))),?_,?_,?_⟩
  · intro i x
    constructor
    · rintro ⟨z,hz,rfl,dx⟩
      obtain ⟨k,hk⟩ := shape z hz
      rw [hk] at dx
      exact dx.1
    · intro h
      let k := (passed I (localList location i l) x).length
      have live : ∃ y, D (i,k) y := ⟨x,h,rfl⟩
      have hit : (i,k) ∈ ts := tickets_complete s location l i ⟨x,h.1⟩ k
        (List.length_filter_le ..)
      refine ⟨⟨i,D (i,k),fiber_convex s sc l location I ic (i,k),live⟩,?_,rfl,h,rfl⟩
      exact (mem _).mpr (List.mem_filterMap.mpr ⟨_,hit,by unfold emit; rw [dite_eq_left live]⟩)
  · intro z hz w hw same x zx wx
    obtain ⟨i,hi⟩ := shape z hz
    obtain ⟨j,hj⟩ := shape w hw
    rw [same] at hi
    rw [hi] at zx
    rw [hj] at wx
    have eq : i = j := zx.2.symm.trans wx.2
    exact GapSlice.ext same (by rw [hi,hj,eq])

  · intro z hz none
    have nil (x : X) : passed I (localList location z.idx l) x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hl,y,hy,_⟩ := passed_mem.mp ha
      obtain ⟨mem,eq⟩ := localMem.mp hl
      exact none y ⟨a,mem,eq,hy⟩
    obtain ⟨k,hk⟩ := shape z hz
    obtain ⟨x,hx⟩ := z.live
    rw [hk] at hx
    funext y
    rw [hk]
    refine propext ⟨fun h => h.1.1,fun h => ⟨⟨h,none y⟩,?_⟩⟩
    exact (congrArg List.length ((nil y).trans (nil x).symm)).trans hx.2

end MISR.Walk.Overlay

