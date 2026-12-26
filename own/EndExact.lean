module
public import EndOwnership

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] {next : Copy P X → Option (Copy P X)}
  {U : Layer X P X 2 next} {V : X → Prop} {R : ReturnMap X}
namespace EndPair
open EndSplit
variable [Std.IsLinearOrder X] (H : EndPair U V R)

def joinEdge (z w : Copy P X) := ∃ t, R.cut V t ∧
  Unordered z w ((U.rows (H.idx false)).tip false t) ((U.rows (H.idx true)).tip false (R.rho t))

theorem bridge_edges (t : X) (z w : Copy P X) :
    H.bridge.parts.strip.Adj t z w ↔
    (∃ r, (U.rows (H.idx r)).Adj (R.coord r t) z w) ∨
    Unordered z w ((U.rows (H.idx false)).tip false t) ((U.rows (H.idx true)).tip false (R.rho t)) := by
  have eq := Parts.build_edges U _ true H.idx false next H.chart (R.cut_convex H.cv)
    (fun _ => false) (fun r => U.links (H.idx r)) (fun _ => H.cross) (fun _ => rfl) t z w
  simp only [or_true,true_and] at eq
  exact eq

theorem emit_primitive (a : Code) {t : X} {z w : Copy P X} (h : (H.emit a).dom t)
    (adj : (H.emit a).parts.strip.Adj t z w) : U.Primitive z w ∨ H.joinEdge z w := by
  rcases a with _|⟨r,b⟩
  · rcases (H.bridge_edges t z w).mp adj with ⟨r,g⟩|e
    · exact .inl ⟨_,_,(H.chart r).inside _ h,g⟩
    · exact .inr ⟨t,h,e⟩
  · exact .inl ⟨H.idx r,t,(H.residualChart r b).inside _ h,adj⟩

theorem inherited {z w : Copy P X} (old : U.Primitive z w) : H.layer.Primitive z w := by
  obtain ⟨a,x,h,adj⟩ := old
  obtain ⟨i,r,t,_,dt,e,q⟩ := H.complete a x h
  refine ⟨i,t,?_,?_⟩
  · change (H.output i).parts.strip.dom t
    rwa [(H.output i).parts.dom]
  · change (H.output i).parts.strip.Adj t z w
    rw [← e,← q] at adj
    unfold output at adj ⊢
    rcases ai : address i with _|⟨s,b⟩ <;> rw [ai] at adj
    · exact (H.bridge_edges t z w).mpr (.inl ⟨r,adj⟩)
    · exact adj

/-- No edge is fabricated or dropped. The only extra links come from
the original two-sided restriction, with both orientations present. -/
theorem exact_edges (z w : Copy P X) :
    H.layer.Primitive z w ↔ U.Primitive z w ∨ H.joinEdge z w := by
  constructor
  · rintro ⟨i,t,h,a⟩
    change (H.output i).parts.strip.dom t at h
    rw [(H.output i).parts.dom] at h
    exact H.emit_primitive (address i) h a
  · rintro (old|⟨t,h,g⟩)
    · exact H.inherited old
    · refine ⟨0,t,?_,(H.bridge_edges t z w).mpr (.inr g)⟩
      change H.bridge.parts.strip.dom t
      rwa [H.bridge.parts.dom]

end EndPair

end MISR.Walk.Overlay.Cyclic

