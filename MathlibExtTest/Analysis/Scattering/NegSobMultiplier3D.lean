/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NegSobMultiplier3D

/-!
# Tests for `NegSobMultiplier3D` (multipliers on `H^s_F`, negative orders included)
-/

namespace MathlibExtTest.Analysis.Scattering.NegSobMultiplier3D

open MathlibExt.Analysis.Scattering.NegSobMultiplier3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 zetaSq)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (sobWt)
open MeasureTheory
open scoped ENNReal

/-- The `H⁻²` case (the `u₂` slot of `𝒳`), constant `4 (∫ |k| ⟨·⟩₁²)²`, at `F = 1`. -/
example {k U : E3 → ℂ} (hk : Measurable k) (hU : Measurable U) :
    ∫⁻ ν, ENNReal.ofReal (sobWt 1 (-2) ν) * ‖conv k U ν‖ₑ ^ 2 ≤
      2 ^ 2 * (∫⁻ z, ‖k z‖ₑ * aw (-2) z) ^ 2 *
        ∫⁻ ν, ENNReal.ofReal (sobWt 1 (-2) ν) * ‖U ν‖ₑ ^ 2 :=
  conv_sobolev_le le_rfl (-2) hk hU

/-- The constant does not depend on `F ≥ 1`: the same `aw` at `F = 10⁶`, `s = -1`. -/
example {k U : E3 → ℂ} (hk : Measurable k) (hU : Measurable U) :
    ∫⁻ ν, ENNReal.ofReal (sobWt (10 ^ 6) (-1) ν) * ‖conv k U ν‖ₑ ^ 2 ≤
      2 ^ 1 * (∫⁻ z, ‖k z‖ₑ * aw (-1) z) ^ 2 *
        ∫⁻ ν, ENNReal.ofReal (sobWt (10 ^ 6) (-1) ν) * ‖U ν‖ₑ ^ 2 :=
  conv_sobolev_le (by norm_num) (-1) hk hU

/-- Peetre with `F` on one side is FALSE for small `F` (`a = 0`, `F = 1/2`, `|2πb|² = 1`): this is why
`1 ≤ F` is assumed. -/
example : ¬ ∀ a b : E3, zetaSq (1 / 2) (a + b) ≤ 2 * zetaSq (1 / 2) a * zetaSq 1 b := by
  intro h
  have := h 0 (EuclideanSpace.single 0 (1 / (2 * Real.pi)))
  simp [zetaSq] at this
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at this
  norm_num at this

/--
info: 'MathlibExt.Analysis.Scattering.NegSobMultiplier3D.conv_sobolev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conv_sobolev_le

/--
info: 'MathlibExt.Analysis.Scattering.NegSobMultiplier3D.peetre_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms peetre_zpow

end MathlibExtTest.Analysis.Scattering.NegSobMultiplier3D
