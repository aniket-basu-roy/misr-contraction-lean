module
public import EndpointStep

/-! # Four elementary cells are sometimes necessary

The pending translation t ↦ t+1 has I=(0,2] and J=(1,3]. Its actual
list is the one pair (1,2), so its marks are precisely 0,1,2,3 up to
repetitions. The four half-open orbit cells are all needed for I △ J.
-/
@[expose] public section
namespace MISR.Walk.Marked.Sharp
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]

def shift (r : Bool) : X := if r then 1 else 0

def data : Pending X 2 (Double.layers (X:=X)) where
  pair := {
    dom := fun x => 0 < x ∧ x ≤ 2
    convex := by
      intro a b d h k l r
      exact ⟨Std.lt_of_lt_of_le h.1 l,Std.le_trans r k.2⟩
    panel := fun _ => ()
    port := id
    level := fun r x => x + shift r
    order := by intro r; left; intro x y _ _ h; grind
    inject := by intro r x y _ _ e; grind }
  free := by intros; rfl
  covered := by
    intro x hx r _ _
    change 0 < x ∧ x ≤ 2 at hx
    refine ⟨0,0,x + shift r,Nat.le_refl 0,?_,rfl⟩
    change -4 ≤ x + shift r ∧ x + shift r ≤ 4
    cases r <;> simp [shift] <;> grind
  path := by intro _ _ _ _ _ _ _ _ _; rfl

theorem cell {x : X} (h : 0 < x ∧ x ≤ 2) : data.cell Double.key x := by
  refine ⟨h,fun _ r => ⟨rfl,x + shift r,?_,?_⟩⟩
  · change -4 ≤ x + shift r ∧ x + shift r ≤ 4
    cases r <;> simp [shift] <;> grind
  · cases r <;> rfl

theorem coord (r : Bool) {x : X} (h : data.cell Double.key x) :
    data.coordinate 0 r x h = x + shift r := (data.coordinate_spec 0 r _ h).2

theorem full : (data (X:=X)).FullLegs := by
  rintro r _ y _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ l u
  change 0 < x ∧ x ≤ 2 at hx
  change 0 < z ∧ z ≤ 2 at hz
  change x + shift r ≤ y at l
  change y ≤ z + shift r at u
  refine ⟨y - shift r,?_,?_⟩
  · change 0 < y - shift r ∧ y - shift r ≤ 2
    grind
  · change y - shift r + shift r = y
    grind

def charts : Charts (data (X:=X)) Double.key 0 where
  conflict := by
    refine ⟨0,2,false,false,true,2,1,rfl,?_,cell (by grind),cell (by grind),?_,?_⟩
    · change -(4:X) ≤ 2 ∧ (2:X) ≤ 4
      grind
    · change (((),(2:X)),false) = (((),2+shift false),false)
      simp [shift] <;> grind
    · change (((),(2:X)),true) = (((),1+shift true),true)
      simp [shift] <;> grind
  full := full
  bounded := ⟨-4,4,fun _ h => h⟩
  signs := ⟨fun _ r => r,by intros; rfl⟩
  path := by intro _ h; exact False.elim (Nat.not_lt_zero _ h)
  pending := by
    intro x y _ _
    change y + shift false ≤ x + shift false ↔ y + shift true ≤ x + shift true
    grind
  legs := fun r => PLOn.translate data.pair.convex (shift r)
  rows := fun _ => (PLOn.translate Double.row.convex 0).congr (fun x _ => Semiring.add_zero x)

def pair : {t : X // data.cell Double.key t} := ⟨1,cell (by grind)⟩

def actual : List {t : X // data.cell Double.key t} := [pair]

theorem coordinates :
    data.coordinate 0 false pair.val pair.property = (1 : X) ∧
    data.coordinate 0 true pair.val pair.property = (2 : X) := by
  rw [coord,coord]
  change (1 : X) + 0 = 1 ∧ (1 : X) + 1 = 2
  grind

theorem range (r : Bool) (x : X) :
    data.imageAt Double.key 0 r x ↔ shift r < x ∧ x ≤ 2 + shift r := by
  constructor
  · rintro ⟨u,h,rfl⟩
    rw [coord]
    have d : 0 < u ∧ u ≤ 2 := h.1
    grind
  · intro h
    refine ⟨x - shift r,cell (by grind),?_⟩
    rw [coord]
    grind

theorem delta_iff (x : X) :
    (data.imageAt Double.key 0 false x ∧ ¬ data.imageAt Double.key 0 true x ∨
     data.imageAt Double.key 0 true x ∧ ¬ data.imageAt Double.key 0 false x)
    ↔ (0 < x ∧ x ≤ 1) ∨ (2 < x ∧ x ≤ 3) := by
  rw [range,range]
  simp only [shift,ite_true,Bool.false_eq_true,ite_false]
  grind

variable (c : Complete X)

theorem limits (r : Bool) :
    (charts.window c).low r = shift r ∧ (charts.window c).high r = 2 + shift r := by
  let W := charts.window c
  let d := W.side r
  have D (x : X) : W.dom r x ↔ shift r < x ∧ x ≤ 2 + shift r := range r x
  have top := d.bounds ((D _).mpr ⟨show shift r < 2 + (shift r : X) by grind,Std.le_refl _⟩)
  refine ⟨Std.le_antisymm ?_ ((d.bot _).mpr (fun _ h => Std.le_of_lt ((D _).mp h).1)),
    Std.le_antisymm ((d.top _).mpr (fun _ h => ((D _).mp h).2)) top.2⟩
  change d.lo ≤ shift r
  apply Std.not_lt.mp
  intro h
  let mid := (2:X)⁻¹ * (d.lo + shift r)
  have e : 2*mid = d.lo + shift r := by
    unfold mid
    rw [← Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have k : d.lo ≤ mid := (d.bounds ((D mid).mpr (by grind))).1
  grind

theorem marks : charts.marks c actual = [0,2,1,3,1,2] := by
  change [(charts.window c).low false,(charts.window c).high false,
    (charts.window c).low true,(charts.window c).high true,
    data.coordinate 0 false pair.val pair.property,
    data.coordinate 0 true pair.val pair.property] = _
  rw [(limits c false).1,(limits c false).2,(limits c true).1,(limits c true).2,
    (coordinates (X:=X)).1,(coordinates (X:=X)).2]
  simp [shift] <;> grind

theorem forward (x : X) : (charts.line c).map false x = x + 1 := by
  let W := charts.window c
  by_cases a : x ≤ W.low false
  · change W.extend false x = _
    rw [W.left false a,Bool.not_false,(limits c true).1,(limits c false).1]
    simp [shift] <;> grind
  by_cases b : W.high false ≤ x
  · change W.extend false x = _
    rw [W.right false b,Bool.not_false,(limits c true).2,(limits c false).2]
    simp [shift] <;> grind
  have h := (W.side false).inner (Std.not_le.mp a) (Std.not_le.mp b)
  have u := (range false x).mp h
  have k : 0 < x ∧ x ≤ 2 := by simp [shift] at u; grind
  let t : {t : X // data.cell Double.key t} := ⟨x,cell k⟩
  have f := charts.actual_step c t
  rw [coord,coord] at f
  change (charts.line c).map false (x+0) = x+1 at f
  rwa [Semiring.add_zero] at f

noncomputable def part : Component (charts.line c) (charts.marks c actual) where
  dir := false
  a := 0
  b := 3
  first := by simp [marks]
  last := by simp [marks]
  connected := by
    intro x _
    change x < (charts.line c).map false x
    rw [forward]
    grind
  bounds := by
    intro y h _
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at h
    grind

theorem advance (i : Nat) : (part c).grid.z (i+1) = (part c).grid.z i + 1 :=
  ((part c).grid.step i).symm.trans (forward c _)

theorem orbit :
    (part c).grid.z 0 = 0 ∧ (part c).grid.z 1 = 1 ∧ (part c).grid.z 2 = 2 ∧
      (part c).grid.z 3 = 3 ∧ (part c).grid.z 4 = 4 := by
  have zero : (part c).grid.z 0 = 0 := rfl
  have one := advance c 0
  have two := advance c 1
  have three := advance c 2
  have four := advance c 3
  grind

theorem count : (part c).count c = 4 :=
  (charts.line c).landing false 0 3 (part c).move c (part c).connected
    (part c).ordered (i:=3) (orbit c).2.2.2.1

noncomputable def tile (i : Fin 4) : Cell (charts.line c) (charts.marks c actual) c :=
  ⟨part c,⟨i.val,by rw [count]; exact i.isLt⟩⟩

theorem tile_inj {i j : Fin 4} (h : tile c i = tile c j) : i = j :=
  Fin.ext (congrArg (fun E => E.idx.val) h)

theorem distinct : [tile c 0,tile c 1,tile c 2,tile c 3].Nodup := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,not_false_eq_true,and_true,_root_.not_or]
  exact ⟨⟨fun h => (show (0:Fin 4) ≠ 1 by decide) (tile_inj c h),
    fun h => (show (0:Fin 4) ≠ 2 by decide) (tile_inj c h),
    fun h => (show (0:Fin 4) ≠ 3 by decide) (tile_inj c h)⟩,
    ⟨fun h => (show (1:Fin 4) ≠ 2 by decide) (tile_inj c h),
    fun h => (show (1:Fin 4) ≠ 3 by decide) (tile_inj c h)⟩,
    fun h => (show (2:Fin 4) ≠ 3 by decide) (tile_inj c h)⟩

def delta (x : X) : Prop :=
  data.imageAt Double.key 0 false x ∧ ¬ data.imageAt Double.key 0 true x ∨
  data.imageAt Double.key 0 true x ∧ ¬ data.imageAt Double.key 0 false x

theorem four_hits :
    ∀ E ∈ [tile c 0,tile c 1,tile c 2,tile c 3], ∃ x, E.owns x ∧ delta x := by
  intro E h
  obtain ⟨zero,one,two,three,four⟩ := orbit c
  let mid := (2:X)⁻¹
  have half : 2*mid = 1 := Field.mul_inv_cancel (by grind)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨mid,?_,(delta_iff _).mpr (by grind)⟩
    change ¬ mid < (part c).grid.z 0 ∧ mid < (part c).grid.z 1
    rw [zero,one]
    grind
  · refine ⟨1,?_,(delta_iff _).mpr (by grind)⟩
    change ¬ (1:X) < (part c).grid.z 1 ∧ (1:X) < (part c).grid.z 2
    rw [one,two]
    grind
  · refine ⟨2+mid,?_,(delta_iff _).mpr (by grind)⟩
    change ¬ 2+mid < (part c).grid.z 2 ∧ 2+mid < (part c).grid.z 3
    rw [two,three]
    grind
  · refine ⟨3,?_,(delta_iff _).mpr (by grind)⟩
    change ¬ (3:X) < (part c).grid.z 3 ∧ (3:X) < (part c).grid.z 4
    rw [three,four]
    grind

/-- Even if a candidate list can repeat cells or use cells from other
components, it cannot cover the symmetric difference with fewer than four. -/
theorem sharp (l : List (Cell (charts.line c) (charts.marks c actual) c))
    (cover : ∀ x, delta x → ∃ E ∈ l, E.owns x) : 4 ≤ l.length := by
  apply (distinct c).length_le_of_subset
  intro E h
  obtain ⟨x,hx,dx⟩ := four_hits c E h
  obtain ⟨F,f,fx⟩ := cover x dx
  exact Cell.unique fx hx ▸ f

end MISR.Walk.Marked.Sharp
