module
public import InstallBase
public import InstallInteriorChart

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

variable [Std.IsLinearOrder X] (k : Fin m)

def Perform (q : B.Key) :=
  R.D.Accept R.π q ∧ ∀ r, R.D.omitAt q r ≠ k

/-- A job has one input on a maximizing interior, two elsewhere. -/
noncomputable def two (k : Fin m) : B.Work → Bool := by
  classical
  exact fun w => match w with
    | .inl a => decide (¬ (B.pending a.1).InternalAt a.2 k)
    | .inr _ => true

omit [Std.IsLinearOrder X] in
theorem double_iff (a : Label J m N) :
    two (B:=B) k (.inl a) = true ↔ ¬ (B.pending a.1).InternalAt a.2 k := by
  classical
  simp [two]

noncomputable def cyclic : B.Work → Bool
  | .inl a => !(two (B:=B) k (.inl a)) && decide (R.omitIndex a ≠ k)
  | .inr _ => false

omit [Std.IsLinearOrder X] in
theorem double_path (w : B.Work) (h : two k w = true) : R.cyclic k w = false := by
  cases w <;> simp [cyclic,h]

def region : B.Work → X → Prop
  | .inl a, t => (B.batch a).reserve false t ∧
      (two (B:=B) k (.inl a) = true → (B.batch a).reserve true t)
  | .inr q, t => R.D.cell q t ∧ R.Perform k q

theorem region_convex (w : B.Work) : ConvexI (R.region k w) := by
  cases w with
  | inl a =>
    intro x y z hx hz xy yz
    exact ⟨R.convex a false hx.1 hz.1 xy yz,
      fun g => R.convex a true (hx.2 g) (hz.2 g) xy yz⟩
  | inr q =>
    intro x y z hx hz xy yz
    exact ⟨R.D.convex q hx.1 hz.1 xy yz,hx.2⟩

theorem sub (w : B.Work) (t : X) (h : R.region k w t) :
    (B.pending w.parent.1).cell w.parent.2 t := by
  cases w with
  | inl a => exact ((B.batch a).closed false t h.1).1
  | inr q => exact (Point.origin (p:=⟨q.1,t,h.1.1⟩)).1

theorem double_resolved {w : B.Work} (two' : two k w = true)
    {t : X} (h : R.region k w t) : R.Resolved w.parent t := by
  cases w with
  | inl a =>
    left
    intro r
    cases r
    · exact h.1
    · exact h.2 two'
  | inr q => exact .inr ⟨q,rfl,h.1,h.2.1⟩

def port (w : B.Work) (r : Bool) (t : X) := (B.pending w.parent.1).pair.tip r t
def idx (w : B.Work) (r : Bool) := (w.parent.2 k r).1
def endSlot (w : B.Work) (r : Bool) := (w.parent.2 k r).2
noncomputable def coord (w : B.Work) (r : Bool) :=
  (B.pending w.parent.1).rowEval w.parent.2 k r

noncomputable def chart (w : B.Work) (r : Bool) :
    Strip.Chart ((L k.val).rows (idx k w r)) (R.region k w) :=
  (B.pending w.parent.1).rowChart _ (R.region_convex k w) (R.sub k w)
    (R.full _) k r

theorem tip (w : B.Work) (r : Bool) {t : X} (h : R.region k w t) :
    ((L k.val).rows (idx k w r)).tip (endSlot k w r) (coord k w r t) = port w r t :=
  (B.pending w.parent.1).rowChart_tip _ (R.region_convex k w) (R.sub k w)
    (R.full _) k r h

theorem own {w : B.Work} {t : X} (h : R.region k w t) (r : Bool) :
    (L k.val).terminalAt (w.parent.2 k r) (port w r t) :=
  (R.sub k w t h).2 k r

theorem together {w b : B.Work} {t x : X} {r s : Bool}
    (h : R.region k w t) (g : R.region k b x)
    (hi : idx k w r = idx k b s) (hu : coord k w r t = coord k b s x) :
    (L k.val).Together (port w r t) (port b s x) := by
  have d := (R.chart k w r).inside t h
  have e := (R.chart k b s).inside x g
  change ((L k.val).rows (idx k w r)).dom (coord k w r t) at d
  change ((L k.val).rows (idx k b s)).dom (coord k b s x) at e
  have a := (L k.val).terminal_row (s:=idx k w r) (r:=endSlot k w r) d
  have c := (L k.val).terminal_row (s:=idx k b s) (r:=endSlot k b s) e
  rw [R.tip k w r h] at a
  rw [R.tip k b s g] at c
  rw [hi,hu] at a
  exact ⟨_,_,_,_,a,c⟩

noncomputable def jobs : List B.Work := by
  classical
  exact ((R.active.map Sum.inl) ++ (R.D.keys.map Sum.inr) : List B.Work).filter
    fun w => decide (∃ t, R.region k w t)

theorem job_iff (w : B.Work) : w ∈ R.jobs k ↔ ∃ t, R.region k w t := by
  classical
  rw [jobs,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,h⟩ := h
  cases w with
  | inl a =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨a,(R.mem a).mpr
      (((B.pending a.1).mem_atoms a.2).mpr ⟨x,R.sub k (.inl a) x h⟩),rfl⟩)
  | inr q =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q,(R.D.mem_keys q).mpr ⟨x,h.1⟩,rfl⟩)

theorem jobs_bound : (R.jobs k).length ≤ R.active.length + R.D.keys.length := by
  unfold jobs
  exact Nat.le_trans (List.length_filter_le ..) (by simp)

theorem jobs_nd : (R.jobs k).Nodup := by
  unfold jobs
  apply List.Nodup.sublist List.filter_sublist
  rw [List.nodup_append]
  refine ⟨R.nd.map Sum.inl (fun _ _ ne e => ne (Sum.inl.inj e)),
    R.D.nodup.map Sum.inr (fun _ _ ne e => ne (Sum.inr.inj e)),?_⟩
  intro a ha b hb
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
  simp

end MISR.Walk.Overlay.Plan.Round

