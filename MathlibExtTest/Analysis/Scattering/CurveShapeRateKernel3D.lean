/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D`
-/

open Real MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D

/-- The headline at `x_j`-scaled constants: with `ε = C t`, `ε' = C' t` the rate constant is
`t (C'/c + 8 C)`. -/
example (C C' c t : ℝ) (hc : 0 < c) :
    C' * t / c + 4 * (2 * (C * t)) = t * (C' / c + 8 * C) := by
  field_simp; ring

/-- The control: the zero kernel is not a counterexample (`rate_factor_fails` needs `k p ≠ 0`),
and a constant nonzero kernel is. -/
example (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (C c : ℝ) :
    ¬ ∀ t : ℝ, 0 < t →
      |(fun _ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => (1 : ℝ)) p| ≤
        C * t * rexp (-(c * ‖p.1 - p.2‖)) * ‖p.1 - p.2‖⁻¹ :=
  rate_factor_fails (k := fun _ => 1) one_ne_zero C c

/-! Axiom guards. -/

/-- info: 'MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D.curveShape_rate' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms curveShape_rate

/-- info: 'MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D.rate_factor_fails' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_factor_fails

/-- info: 'MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D.curveShape_rate_C1' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms curveShape_rate_C1

/-- info: 'MathlibExt.Analysis.Scattering.CurveShapeRateKernel3D.rate_needs_diag' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rate_needs_diag
