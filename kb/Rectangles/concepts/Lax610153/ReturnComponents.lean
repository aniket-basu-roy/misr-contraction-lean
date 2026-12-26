module
/- Modified for this integration by exposing the module interface. -/
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.OrdConnectedComponent
@[expose] public section

/-!
---
title: Moving components of a return
type: definition
---
A moving component is an interval of real coordinates with no fixed point.
-/
namespace Lax610153.ReturnComponents

def component (h : ℝ ≃o ℝ) (z : ℝ) : Set ℝ :=
  {x | ∀ y ∈ Set.Icc (min z x) (max z x), h y ≠ y}

end Lax610153.ReturnComponents
