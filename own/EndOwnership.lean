module
public import EndSplice

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] {next : Copy P X → Option (Copy P X)}
  {U : Layer X P X 2 next} {V : X → Prop} {R : ReturnMap X}
namespace EndPair
open EndSplit
variable [Std.IsLinearOrder X] (H : EndPair U V R)

theorem all_paths (i : Fin 5) : (H.layer.rows i).cyclic = false := by
  change (H.output i).parts.strip.cyclic = false
  rw [(H.output i).parts.flag]
  unfold output
  rcases address i with _|⟨a,b⟩ <;> rfl

theorem covered (v : P × X) : H.layer.covered v ↔ U.covered v :=
  Assembly.covered H.output H.once H.complete v

theorem owner {v : P × X} (h : U.covered v) :
    ∃ i j t, H.layer.rowAt i j t v ∧
      ∀ i' j' t', H.layer.rowAt i' j' t' v → i' = i ∧ j' = j ∧ t' = t := by
  obtain ⟨i,j,t,u⟩ := (H.covered v).mpr h
  exact ⟨i,j,t,u,fun _ _ _ g => H.layer.row_unique g u⟩

theorem assigned {v : P × X} {t : X} {i : Fin 5} {r : Bool} {j : Nat}
    (useSide : r = false ∨ (H.output i).two = true) (ht : (H.output i).dom t)
    (h : U.rowAt ((H.output i).idx r) j ((H.output i).u r t) v) :
    ∃ d, H.layer.rowAt i d t v ∧
      ∀ l e x, H.layer.rowAt l e x v → l = i ∧ e = d ∧ x = t := by
  obtain ⟨d,hd,side,row⟩ := (H.output i).parts.onto r useSide j h.1
  have a : H.layer.rowAt i d t v := by
    refine ⟨hd,?_,?_⟩
    · change (H.output i).parts.strip.dom t
      rwa [(H.output i).parts.dom]
    · change ((H.output i).parts.strip.entry t d).1 = v
      rw [(H.output i).parts.vertex t d hd,side,row]
      exact h.2.2
  exact ⟨d,a,fun _ _ _ b => H.layer.row_unique b a⟩

theorem matched_owner (r : Bool) {v : P × X} {t : X} {j : Nat}
    (h : R.cut V t) (row : U.rowAt (H.idx r) j (R.coord r t) v) :
    ∃ d, H.layer.rowAt 0 d t v ∧
      ∀ l e x, H.layer.rowAt l e x v → l = 0 ∧ e = d ∧ x = t :=
  H.assigned (i:=0) (r:=r) (j:=j) (.inr rfl) h row

theorem residual_owner (r b : Bool) {v : P × X} {x : X} {j : Nat}
    (h : gap V (R.atEnd V r) b x) (row : U.rowAt (H.idx r) j x v) :
    let i := number (some (r,b))
    ∃ d, H.layer.rowAt i d x v ∧
      ∀ l e t, H.layer.rowAt l e t v → l = i ∧ e = d ∧ t = x := by
  intro i
  apply H.assigned (i:=i) (r:=false) (j:=j) (.inl rfl)
  · unfold i output
    rw [address_number]
    exact h
  · unfold i output
    rw [address_number]
    exact row

theorem singleton_owner (a : X) (one : ∀ t, R.cut V t ↔ t = a) (r : Bool)
    {v : P × X} {j : Nat} {x : X} (row : U.rowAt (H.idx r) j x v) :
    (∃ d t, H.layer.rowAt 0 d t v) ↔ x = R.coord r a := by
  constructor
  · rintro ⟨d,t,placed⟩
    by_cases hit : R.atEnd V r x
    · exact (R.singleton_end V a one r x).mp hit
    have hx := row.2.1
    rw [H.dom] at hx
    obtain ⟨b,g⟩ := EndSplit.gap_cover hx hit
    obtain ⟨_,_,un⟩ := H.residual_owner r b g row
    have eq := congrArg address (un _ _ _ placed).1
    rw [address_number] at eq
    contradiction
  · rintro rfl
    obtain ⟨d,w,_⟩ := H.matched_owner r ((one a).mpr rfl) row
    exact ⟨d,a,w⟩

end EndPair

end MISR.Walk.Overlay.Cyclic

