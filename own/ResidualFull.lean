module
public import DecisionTable

/-! # The interval-image hypothesis for all residual atoms

Bare Pending maps have oriented injective legs. A link between intervals
also has full leg images. The returning charts already contain this fact.
For an active plain atom the statement below needs it only on that cell.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Overlay.Plan Lean.Grind
variable {X P J : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}

def PlainImages (H : Pending X m L) (s : Signature m N) :=
  ¬ H.Internal s → ∀ r, ConvexI (fun y => ∃ x, H.cell s x ∧ H.pair.level r x = y)

namespace Treatment
theorem regular (D : Treatment H s) (c : Complete X) (res : Fin m)
    (active : s ∈ H.atoms) (full : PlainImages H s)
    {G : Pending X m L} (mem : G ∈ (D.localBatch c res).pieces) :
    G.FullLegs ∧ ∃ t, G.pair.dom t := by
  cases D with
  | plain h =>
    change G ∈ (Batch.plain h).pieces at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨full h,(H.mem_atoms s).mp active⟩
  | returning j A ts =>
    have ok := (Classical.choose_spec (A.retained_fringe c ts res)).2.2.1 G mem
    obtain ⟨t,_,ht⟩ := ok.2.1
    exact ⟨ok.1,t.val,ht⟩
end Treatment

namespace Family
variable (F : Family J X m L) (c : Complete X) (res : Fin m)

def PlainFull := ∀ i s, s ∈ (F.pending i).atoms → PlainImages (F.pending i) s

omit [LT X] [Std.LawfulOrderLT X] [OrderedRing X] in
theorem plain_of_full (full : ∀ i, (F.pending i).FullLegs) : F.PlainFull :=
  fun i s _ _ r => (F.pending i).leg_image_convex (full i) s r

theorem residual_regular (h : F.PlainFull) (a : (F.plan c res).Atom) :
    a.piece.FullLegs ∧ ∃ t, a.dom t :=
  (F.treatment a.parent).regular c res a.active (h _ _ a.active) a.mem

theorem residual_full (h : F.PlainFull) : (F.plan c res).Full :=
  fun a => (F.residual_regular c res h a).1

theorem decision_data (h : F.PlainFull) :
    Nonempty (DecisionData (F.plan c res)) := by
  obtain ⟨l,nd,all⟩ := (F.plan c res).population F.ids F.all
  exact ⟨⟨Nat.zero_lt_of_lt res.isLt,F.residual_full c res h,l,nd,all⟩⟩

end Family
end MISR.Walk.Marked
