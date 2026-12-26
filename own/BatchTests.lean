module
public import BatchCharts
public import OldPath

/-! # An uncharged auxiliary pair with just one reserved leg

For the map t ↦ 2t, the auxiliary parameter 1 has coordinates 1 and 2.
The old path opposite its first leg ends at the second leg of the
*different* parameter 1/2, also reserved. The example uses a path of
length zero in both versions.
-/
@[expose] public section
namespace MISR.Walk.Marked.Double
open Overlay Lean.Grind
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
  [Field X] [OrderedRing X] (c : Complete X)

theorem one_reserved :
    let B := charts.batch c actual 0
    auxiliary (X:=X) ∉ actual ∧ ¬ charts.Cut c actual 0 1 2 ∧
    B.reserve false 1 ∧ ¬ B.reserve true 1 ∧ ¬ B.covers 1 ∧
    ∃ y, y ≠ 1 ∧ 2*y = 1 ∧ B.reserve true y ∧
      ∀ k : Fin 2, (layers k.val).Across (data.pair.tip false 1) (data.pair.tip true y) := by
  intro B
  obtain ⟨aux,ex,ey,a,b,_,safe⟩ := auxiliary_crosses c
  have first : B.reserve false 1 :=
    (charts.batch_reserve c actual 0 false auxiliary.property).mpr (ex.symm ▸ a)
  have second : ¬ B.reserve true 1 := by
    intro h
    have u := (charts.batch_reserve c actual 0 true auxiliary.property).mp h
    exact b (ey ▸ u)
  refine ⟨aux,safe,first,second,?_,?_⟩
  · rintro ⟨G,hG,t⟩
    exact ((B.origin G hG _ t).2 false).2 first
  · obtain ⟨_,k,u,q,v,y,other,_,path,dom,ea,eb⟩ := B.closed false 1 first
    have a1 : u = 1 := congrArg (fun p => p.1.2) ea
    have a2 : u = 2*y := congrArg (fun p => p.1.2) eb
    exact ⟨y,fun e => second (e ▸ other), a2.symm.trans a1,other,
      fun _ => ⟨v,u,q,path,dom,ea,eb⟩⟩
end MISR.Walk.Marked.Double
