module
public import Scan

/-!
# The ordinary blocks between half-open moving blocks

We test both ends of a moving block with the same comparison. Its left
boundary belongs to that block and its right boundary belongs to the next
piece. For an original range endpoint we use both weak and strict tests.
This isolates that point if it lies in the complement. Only signatures
attained by a free point give ordinary blocks.
-/
@[expose] public section
namespace MISR.Walk.Marked

structure Layout (X K : Type) [LE X] [LT X] where
  left : K → X
  right : K → X
  ends : List X

namespace Layout
variable {X K : Type} [LE X] [LT X] (L : Layout X K)

def Moving (b : K) (x : X) : Prop := L.left b ≤ x ∧ x < L.right b

def Free (x : X) : Prop := ∀ b, ¬ L.Moving b x

abbrev Test := (K ⊕ {e // e ∈ L.ends}) × Bool

def code (x : X) : L.Test → Prop
  | (.inl b,false) => L.left b ≤ x
  | (.inl b,true) => L.right b ≤ x
  | (.inr e,false) => e.val ≤ x
  | (.inr e,true) => e.val < x

def Gap := {v : L.Test → Prop // ∃ x, L.Free x ∧ L.code x = v}

def Own (g : L.Gap) (x : X) : Prop := L.code x = g.val

theorem cover {x : X} (h : L.Free x) : ∃ g, L.Own g x :=
  ⟨⟨L.code x,x,h,rfl⟩,rfl⟩

theorem unique {g d : L.Gap} {x : X} (h : L.Own g x) (k : L.Own d x) : g = d :=
  Subtype.ext (Eq.trans (Eq.symm h) k)

theorem point (g : L.Gap) : ∃ x, L.Own g x := by
  obtain ⟨x,_,h⟩ := g.property
  exact ⟨x,h⟩

theorem agree {g : L.Gap} {x y : X} (h : L.Own g x) (k : L.Own g y) (t : L.Test) :
    L.code x t ↔ L.code y t := Iff.of_eq (congrFun (Eq.trans h (Eq.symm k)) t)

variable [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

theorem free {g : L.Gap} {x : X} (h : L.Own g x) : L.Free x := by
  obtain ⟨y,hy,k⟩ := g.property
  rintro b ⟨lo,hi⟩
  exact hy b ⟨(L.agree h k (.inl b,false)).mp lo,
    Std.not_le.mp (fun e => Std.not_le.mpr hi ((L.agree h k (.inl b,true)).mpr e))⟩

theorem ends_eq {g : L.Gap} {x y : X} (h : L.Own g x) (k : L.Own g y)
    {e : X} (me : e ∈ L.ends) : (x < e ↔ y < e) ∧ (e < x ↔ e < y) := by
  refine ⟨?_,L.agree h k (.inr ⟨e,me⟩,true)⟩
  rw [← Std.not_le,← Std.not_le]
  exact not_congr (L.agree h k (.inr ⟨e,me⟩,false))

theorem isolated {g : L.Gap} {e : X} (h : L.Own g e) (me : e ∈ L.ends) (x : X) :
    L.Own g x ↔ x = e := by
  constructor
  · intro k
    obtain ⟨a,b⟩ := L.ends_eq k h me
    exact Std.le_antisymm (Std.not_lt.mp (fun hx => Std.lt_irrefl (b.mp hx)))
      (Std.not_lt.mp (fun hx => Std.lt_irrefl (a.mp hx)))
  · rintro rfl
    exact h

theorem mono {x y : X} (xy : x ≤ y) (t : L.Test) : L.code x t → L.code y t := by
  rcases t with ⟨b|e,r⟩
  · cases r <;> exact fun h => Std.le_trans h xy
  · cases r
    · exact fun h => Std.le_trans h xy
    · exact fun h => Std.lt_of_lt_of_le h xy

theorem convex (g : L.Gap) : Overlay.ConvexI (L.Own g) := by
  intro x y z a b xy yz
  apply Eq.trans _ a
  funext t
  exact propext ⟨fun h => (L.agree b a t).mp (L.mono yz t h),L.mono xy t⟩

theorem side {x : X} (hx : L.Free x) (b : K) (pos : L.left b < L.right b) :
    L.right b ≤ x ↔ L.left b ≤ x :=
  ⟨fun h => Std.le_trans (Std.le_of_lt pos) h,
   fun h => Std.not_lt.mp (fun r => hx b ⟨h,r⟩)⟩

/-- Away from original endpoints, a convex interval in the complement
is in one ordinary block. There are no extra cuts in a gap. -/
theorem maximal (pos : ∀ b, L.left b < L.right b) {D : X → Prop}
    (conv : Overlay.ConvexI D) (unoccupied : ∀ x, D x → L.Free x)
    (avoid : ∀ x, D x → x ∉ L.ends) {g : L.Gap} {x : X}
    (h : L.Own g x) (hx : D x) : ∀ y, D y → L.Own g y := by
  intro y hy
  have noHit (e : X) (ne : ¬ D e) : e ≤ y ↔ e ≤ x :=
    ⟨fun a => Std.not_lt.mp (fun b => ne (conv hx hy (Std.le_of_lt b) a)),
     fun a => Std.not_lt.mp (fun b => ne (conv hy hx (Std.le_of_lt b) a))⟩
  have same (b : K) : L.left b ≤ y ↔ L.left b ≤ x :=
    noHit _ (fun d => unoccupied _ d b ⟨Std.le_refl _,pos b⟩)
  apply Eq.trans _ h
  funext t
  apply propext
  rcases t with ⟨b|e,r⟩
  · cases r
    · exact same b
    · exact (L.side (unoccupied y hy) b (pos b)).trans
        ((same b).trans (L.side (unoccupied x hx) b (pos b)).symm)
  · have ne : ¬ D e.val := fun d => avoid _ d e.property
    cases r
    · exact noHit _ ne
    · have strict (z : X) (hz : D z) : e.val < z ↔ e.val ≤ z :=
        ⟨Std.le_of_lt,fun a => Std.not_le.mp
          (fun b => ne ((Std.le_antisymm b a) ▸ hz))⟩
      exact (strict _ hy).trans ((noHit _ ne).trans (strict _ hx).symm)

/-- Increasing the coordinate only turns tests on. Equal numbers of
satisfied tests therefore force agreement on every listed test, including
when a threshold occurs more than once. -/
theorem enumerate (ts : List L.Test)
    (separates : ∀ x y, L.Free x → L.Free y →
      (∀ t ∈ ts, L.code x t ↔ L.code y t) → L.code x = L.code y) :
    ∃ s : List L.Gap, s.Nodup ∧ s.length ≤ ts.length + 1 ∧ ∀ g, g ∈ s := by
  classical
  let test := fun x t => decide (L.code x t)
  let bits := fun x => ts.filter (test x)
  let rank := fun x => (bits x).length
  have ordered {x y : X} (xy : x ≤ y) (e : rank x = rank y) : bits x = bits y := by
    have a : (fun t => test x t && test y t) = test x := by
      funext t
      by_cases h : L.code x t
      · simp [test,h,L.mono xy t h]
      · simp [test,h]
    have sub : List.Sublist (bits x) (bits y) := by
      have ht := List.filter_sublist (p:=test x) (l:=bits y)
      unfold bits at ht
      rwa [List.filter_filter,a] at ht
    exact sub.eq_of_length e
  have determine {x y : X} (hx : L.Free x) (hy : L.Free y) (e : rank x = rank y) :
      L.code x = L.code y := by
    have eq : bits x = bits y :=
      Std.le_total.elim (fun xy => ordered xy e) (fun yx => (ordered yx e.symm).symm)
    apply separates x y hx hy
    intro t ht
    have both : t ∈ bits x ↔ t ∈ bits y := by rw [eq]
    simpa [bits,test,ht] using both
  let admits := fun (i : Nat) (g : L.Gap) => ∃ x, L.Own g x ∧ rank x = i
  let lookup := fun (i : Nat) =>
    if h : ∃ g, admits i g then some (Classical.choose h) else none
  obtain ⟨s,nd,le,mem⟩ := trim ((List.range (ts.length+1)).filterMap lookup)
  have bound := List.length_filterMap_le lookup (List.range (ts.length+1))
  rw [List.length_range] at bound
  refine ⟨s,nd,Nat.le_trans le bound,fun g => (mem g).mpr ?_⟩
  obtain ⟨x,hx⟩ := L.point g
  have ex : ∃ d, admits (rank x) d := ⟨g,x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := Classical.choose_spec ex
  have eq := L.unique hy (d:=g) (Eq.trans (determine (L.free hy) (L.free hx) e) hx)
  apply List.mem_filterMap.mpr
  refine ⟨rank x,List.mem_range.mpr (Nat.lt_succ_of_le (List.length_filter_le _ _)),?_⟩
  unfold lookup
  rw [dite_eq_left ex,eq]

def endpointTests : List L.Test :=
  (L.ends.attach.map fun e => (.inr e,false)) ++
  (L.ends.attach.map fun e => (.inr e,true))

omit [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem endpoint_mem (e : {x // x ∈ L.ends}) (r : Bool) :
    (.inr e,r) ∈ L.endpointTests := by
  cases r <;> simp [endpointTests]

theorem finite (l : List K) (hl : ∀ b, b ∈ l) :
    ∃ s : List L.Gap, s.Nodup ∧ ∀ g, g ∈ s := by
  let ts : List L.Test := (l.map fun b => ((.inl b,false) : L.Test)) ++
    (l.map fun b => ((.inl b,true) : L.Test)) ++ L.endpointTests
  have all (t : L.Test) : t ∈ ts := by
    rcases t with ⟨b|e,r⟩
    · cases r <;> simp [ts,hl]
    · exact List.mem_append_right _ (L.endpoint_mem e r)
  obtain ⟨s,h,_,a⟩ := L.enumerate ts
    (fun _ _ _ _ same => funext fun t => propext (same t (all t)))
  exact ⟨s,h,a⟩

/-- For nonempty moving blocks only the left test of each block is
needed on the complement. Each extra endpoint costs at most two tests. -/
theorem finite_bound (l : List K) (hl : ∀ b, b ∈ l) (pos : ∀ b, L.left b < L.right b) :
    ∃ s : List L.Gap, s.Nodup ∧ s.length ≤ l.length + 2 * L.ends.length + 1 ∧
      ∀ g, g ∈ s := by
  let ts : List L.Test := (l.map fun b => ((.inl b,false) : L.Test)) ++ L.endpointTests
  have sep (x y : X) (hx : L.Free x) (hy : L.Free y)
      (same : ∀ t ∈ ts, L.code x t ↔ L.code y t) : L.code x = L.code y := by
    funext t
    apply propext
    rcases t with ⟨b|e,r⟩
    · have a : L.left b ≤ x ↔ L.left b ≤ y :=
        same (.inl b,false) (by simp [ts,hl])
      cases r
      · exact a
      · exact (L.side hx b (pos b)).trans (a.trans (L.side hy b (pos b)).symm)
    · exact same _ (List.mem_append_right _ (L.endpoint_mem e r))
  have eq : ts.length = l.length + 2 * L.ends.length := by
    simp [ts,endpointTests,Nat.two_mul]
  rw [← eq]
  exact L.enumerate ts sep

end Layout
end MISR.Walk.Marked
