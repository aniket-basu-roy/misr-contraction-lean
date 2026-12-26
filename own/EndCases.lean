module
public import Resolution
public import RunTests

/-! # Identity returns on exact domains

On one old row let both legs have the identity chart with domain D.
The endpoints may coincide or be excluded. This construction exercises
the actual returning-atom inputs, including the case of no moving blocks.
-/
@[expose] public section
namespace MISR.Walk.Marked.Identity
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
  [Field X] [OrderedRing X]

structure Domain (X : Type) [LE X] [Field X] where
  mem : X → Prop
  convex : ConvexI mem
  bound : ∀ x, mem x → -4 ≤ x ∧ x ≤ 4
  point : ∃ x, mem x

variable (D : Domain X)

def data : Pending X 2 (Double.layers (X:=X)) where
  pair := {
    dom := D.mem
    convex := D.convex
    panel := fun _ => ()
    port := id
    level := fun _ x => x
    order := fun _ => Or.inl (by intro _ _ _ _ h; exact h)
    inject := by intro _ _ _ _ _ e; exact e }
  free := by intros; rfl
  covered := by
    intro x hx r _ _
    exact ⟨0,0,x,Nat.le_refl 0,D.bound _ hx,rfl⟩
  path := by intro _ _ _ _ _ _ _ _ _; rfl

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem cell {x : X} (h : D.mem x) : (data D).cell Double.key x := by
  refine ⟨h,fun _ r => ⟨rfl,x,D.bound _ h,?_⟩⟩
  cases r <;> rfl

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem full : (data D).FullLegs := by
  rintro r _ y _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ p q
  exact ⟨y,D.convex hx hz p q,rfl⟩

def charts : Charts (data D) Double.key 0 where
  conflict := by
    obtain ⟨x,h⟩ := D.point
    exact ⟨0,x,false,false,true,x,x,rfl,D.bound _ h,cell D h,cell D h,rfl,rfl⟩
  full := full D
  bounded := ⟨-4,4,fun _ h => h⟩
  signs := ⟨fun _ r => r,by intros; rfl⟩
  path := by intro _ h; exact False.elim (Nat.not_lt_zero _ h)
  pending := by intro x y _ _; rfl
  legs := fun _ => (PLOn.translate D.convex 0).congr (fun x _ => Semiring.add_zero x)
  rows := fun _ => (PLOn.translate Double.row.convex 0).congr (fun x _ => Semiring.add_zero x)

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem coord (r : Bool) {x : X} (h : (data D).cell Double.key x) :
    (data D).coordinate 0 r x h = x := ((data D).coordinate_spec 0 r x h).2

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem range (r : Bool) (x : X) : (data D).imageAt Double.key 0 r x ↔ D.mem x := by
  constructor
  · rintro ⟨u,h,rfl⟩
    rw [coord]
    exact h.1
  · exact fun a => ⟨x,cell D a,coord D r _⟩

variable (c : Complete X) (actual : List {x // (data D).cell Double.key x}) (res : Fin 2)

/-- The extension is the identity on the entire line. -/
theorem fixed (x : X) : ((charts D).line c).Fixed x := by
  let W := (charts D).window c
  have eq (r : Bool) (z : X) : W.dom r z ↔ D.mem z := range D r z
  have lows : W.low false = W.low true := by
    apply Std.le_antisymm
    · exact ((W.side true).bot _).mpr fun y h =>
        ((W.side false).bounds ((eq false _).mpr ((eq true _).mp h))).1
    · exact ((W.side false).bot _).mpr fun y h =>
        ((W.side true).bounds ((eq true _).mpr ((eq false _).mp h))).1
  have highs : W.high false = W.high true := by
    apply Std.le_antisymm
    · exact ((W.side false).top _).mpr fun y h =>
        ((W.side true).bounds ((eq true _).mpr ((eq false _).mp h))).2
    · exact ((W.side true).top _).mpr fun y h =>
        ((W.side false).bounds ((eq false _).mpr ((eq true _).mp h))).2
  by_cases a : x ≤ W.low false
  · change W.extend false x = x
    rw [W.left false a, Bool.not_false, lows]
    grind
  by_cases b : W.high false ≤ x
  · change W.extend false x = x
    rw [W.right false b, Bool.not_false, highs]
    grind
  have hm := (eq false _).mp ((W.side false).inner (Std.not_le.mp a) (Std.not_le.mp b))
  let t : {x // (data D).cell Double.key x} := ⟨x,cell D hm⟩
  have f := (charts D).actual_step c t
  rw [coord,coord] at f
  exact f

theorem exact_U (x : X) : (charts D).U c actual res x ↔ D.mem x := by
  rw [(charts D).U_fixed c actual res (fixed D c x),Pending.overlap,range,range,and_self]

theorem no_moving (x : X) :
    ¬ ∃ b, ((charts D).candidates c actual res).carrier b x :=
  (((charts D).candidates c actual res).free_iff ((charts D).ends c)).mp
    ((charts D).fixed_free c actual res (fixed D c x))

def singleton : Domain X where
  mem x := x = 0
  convex := point_convex _
  bound := by intro x h; grind
  point := ⟨0,rfl⟩

def halfOpen : Domain X where
  mem x := 0 < x ∧ x ≤ 1
  convex := by intro x y z hx hz xy yz; exact ⟨Std.lt_of_lt_of_le hx.1 xy,Std.le_trans yz hz.2⟩
  bound := by intro x h; grind
  point := ⟨1,by grind⟩

theorem one_point (l : List {x // (data (singleton (X:=X))).cell Double.key x}) :
    (∀ x, (charts singleton).U c l res x ↔ x = 0) ∧
    ∃ g, (charts singleton).Selected c l res (.inr g) ∧
      ∀ x, ((charts singleton).common c l res).owns (.inr g) x ↔ x = 0 := by
  have u := exact_U singleton c l res
  refine ⟨u,?_⟩
  obtain ⟨b,k,h⟩ := (u 0).mpr rfl
  cases b with
  | inl b => exact False.elim (no_moving singleton c l res 0 ⟨b,h⟩)
  | inr g =>
    exact ⟨g,k,fun x => ⟨fun a => (u x).mp ⟨.inr g,k,a⟩,by rintro rfl; exact h⟩⟩

/-- With I = J = (0,1], both geometric ends are isolated as singletons.
The gap at zero is rejected, and the gap at one is selected. -/
theorem half_open_ends (l : List {x // (data (halfOpen (X:=X))).cell Double.key x}) :
    let A := charts halfOpen
    (∀ x, A.U c l res x ↔ 0 < x ∧ x ≤ 1) ∧
    ∃ g h, (∀ x, (A.common c l res).owns (.inr g) x ↔ x = 0) ∧
      (∀ x, (A.common c l res).owns (.inr h) x ↔ x = 1) ∧
      ¬ A.Selected c l res (.inr g) ∧ A.Selected c l res (.inr h) := by
  intro A
  let W := A.window c
  let F := W.side false
  have mem (x : X) : W.dom false x ↔ 0 < x ∧ x ≤ 1 := range halfOpen false x
  have hi : W.high false = 1 :=
    Std.le_antisymm ((F.top _).mpr fun _ h => ((mem _).mp h).2)
      (F.bounds ((mem 1).mpr (by grind))).2
  have lo : W.low false = 0 := by
    refine Std.le_antisymm ?_ ((F.bot _).mpr fun _ h => Std.le_of_lt ((mem _).mp h).1)
    change F.lo ≤ 0
    apply Std.not_lt.mp
    intro p
    let u := (2:X)⁻¹ * F.lo
    have e : 2*u = F.lo := by
      unfold u
      rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
    have l : F.lo ≤ 1 := (F.bounds ((mem 1).mpr (by grind))).1
    have m : F.lo ≤ u := (F.bounds ((mem u).mpr (by grind))).1
    grind
  have e := A.endpoints c false
  rw [show (A.window c).low false = 0 from lo,show (A.window c).high false = 1 from hi] at e
  obtain ⟨g,a⟩ := (A.fixed_endpoint c l res e.1).mp (fixed halfOpen c _)
  obtain ⟨h,b⟩ := (A.fixed_endpoint c l res e.2).mp (fixed halfOpen c _)
  have u : ∀ x, A.U c l res x ↔ 0 < x ∧ x ≤ 1 := exact_U halfOpen c l res
  refine ⟨u,g,h,a,b,fun k => Std.lt_irrefl ((u 0).mp ⟨.inr g,k,(a 0).mpr rfl⟩).1,?_⟩
  exact ((A.common c l res).U_iff ((b 1).mpr rfl)).mp ((u 1).mpr (by grind))

end MISR.Walk.Marked.Identity
