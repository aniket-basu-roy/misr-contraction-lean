module
public import EndPacked

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

open EndFiber
namespace Transfer
variable (T : Transfer P X) (mate : Copy P X → Option (Copy P X))

/-- The matching on transferred copies alone. Fresh links on unused
ports may be supplied separately via CarriedMate. -/
noncomputable def carried (z : Copy P X) : Option (Copy P X) := by
  classical
  exact if h : ∃ x, T.send x = some z then (mate h.choose).bind T.send else none

theorem carried_port {x z : Copy P X} (sent : T.send x = some z) :
    T.carried mate z = (mate x).bind T.send := by
  have existsOld : ∃ a, T.send a = some z := ⟨_,sent⟩
  rw [carried,dite_eq_left existsOld,T.inj _ _ _ existsOld.choose_spec sent]

theorem carries_mate : CarriedMate T mate (T.carried mate) := by
  intro u v y z link a b
  rw [T.carried_port mate a,link]
  exact b

theorem carried_iff (z w : Copy P X) : T.carried mate z = some w ↔
    ∃ a b, mate a = some b ∧ T.send a = some z ∧ T.send b = some w := by
  constructor
  · intro h
    unfold carried at h
    split at h
    · next yes =>
      cases e : mate yes.choose with
      | none => rw [e] at h; contradiction
      | some b =>
        rw [e] at h
        exact ⟨_,b,e,yes.choose_spec,h⟩
    · contradiction
  · rintro ⟨a,b,e,p,q⟩
    exact T.carries_mate mate _ _ _ _ e p q

theorem carried_symm (sym : ∀ x y, mate x = some y → mate y = some x) (z w : Copy P X)
    (h : T.carried mate z = some w) : T.carried mate w = some z := by
  obtain ⟨a,b,e,p,q⟩ := (T.carried_iff mate z w).mp h
  exact T.carries_mate mate _ _ _ _ (sym _ _ e) q p

end Transfer

end MISR.Walk.Overlay.Cyclic

