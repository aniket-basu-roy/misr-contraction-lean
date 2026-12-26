module
/-
SPDX-License-Identifier: Apache-2.0
The outgoing-domain argument follows the reset_cost proof in RenderSize.lean
in Sándor Kisfaludi-Bak's RectangleIndependentSet, Lax 610153, commit
5efe45791efa80dfa1f3fb14acf38370afbe6f3f (Lean formalizers GPT-6.3 Astra
and GPT-6.2 Sol). We work on one layer and require no earlier validity,
cycle length bound, or cost bound.
-/
public import Shadow
public import Lax610153Proofs.StripDomain
public import Lax610153Proofs.TableDomains
@[expose] public section

namespace MISR.Integration

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.BandMaps Lax610153.Strips Lax610153.Predecessor
open Lax610153.Versions (Record)
open Lax610153.StripFamily Lax610153.RowAccounting Lax610153.CyclicStrip
open Lax610153Proofs

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    {M : Layer s} {P : Set Strip}

/-- Every ring owns its zero slot. The slots form a finite union of finite
fibres even without a cap on ring lengths supplied in advance. -/
theorem ringSlots (cycles : Rings r M.rings) :
    (slots M).Finite ∧ M.rings.ncard ≤ (slots M).ncard := by
  let fibre (C : Cycle s) := (fun i : ℕ => (C, i)) '' (Finset.range C.len : Set ℕ)
  have finite : (⋃ C ∈ M.rings, fibre C).Finite :=
    cycles.finite.biUnion fun C _ => (Finset.range C.len).finite_toSet.image _
  have fs : (slots M).Finite := by
    apply finite.subset
    rintro ⟨C,i⟩ ⟨hc,hi⟩
    exact Set.mem_biUnion hc ⟨i,Finset.mem_range.mpr hi,rfl⟩
  exact ⟨fs, Set.ncard_le_ncard_of_injOn (fun C => (C, 0))
      (fun C hC => ⟨hC, (cycles.regular C hC).positive⟩)
      (fun _ _ _ _ eq => congrArg Prod.fst eq) fs⟩

/-- Recover both accounting fields of readiness from a rendered tiling
and the four geometric conditions on the layer. -/
theorem readyOfTiling (cycles : Rings r M.rings) (paired : Paired M.path)
    (sub : ∀ x y, M.path x y → r.P x y)
    (away : ∀ x y, M.path x y → ¬onRing M.rings x)
    (til : Tiling {x ∈ states r | ¬onRing M.rings x} M.path P) :
    Ready r M (2 * layerRows M P) := by
  have stays : ∀ x y, M.path x y → x ∈ {x ∈ states r | ¬onRing M.rings x} :=
    fun x y step => ⟨pair_inside r x y (sub x y step), away x y step⟩
  have flip : ∀ x ∈ {x ∈ states r | ¬onRing M.rings x},
      other x ∈ {x ∈ states r | ¬onRing M.rings x} :=
    fun _ hx => ⟨⟨hx.1.1, hx.1.2⟩, hx.2⟩
  obtain ⟨F, finite, cost, bands, cover⟩ := strip_domain paired til stays flip
  have count := (ringSlots (M := M) cycles).2
  unfold layerRows
  exact ⟨cycles, paired, sub, away, ⟨F, finite, by omega, bands, cover⟩, by omega⟩

end MISR.Integration
