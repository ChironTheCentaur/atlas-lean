/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicApproximationAnyDim

/-!
# Packing density and the Cohn–Elkies bound in every dimension: API checks

Consumers with the exact binders of the public statements and an axiom audit of the headlines.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.PackingDensityAnyDim

open MathlibExt.Geometry.PackingDensityAnyDim
open MeasureTheory Metric
open scoped FourierTransform SchwartzMap

noncomputable section

/-- The trivial bound `Δ_d ≤ 1`. -/
example (d : ℕ) : spherePackingDensity d ≤ 1 := spherePackingDensity_le_one

/-- Periodic approximation, unfolded, in dimension `7`. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Packing 7, P.IsPeriodic ∧
      spherePackingDensity 7 ≤ upperDensity P + ENNReal.ofReal ε :=
  periodicApproximation_holds ε hε

/-- **Cohn–Elkies Theorem 3.1 for `Δ_d`**, with the exact binders. -/
example (d : ℕ) [NeZero d] {r : ℝ} (hr : 0 < r) (f : 𝓢(Space d, ℂ))
    (hf : ∀ y, r ≤ ‖y‖ → (f y).re ≤ 0) (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re)
    (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    spherePackingDensity d ≤ ENNReal.ofReal
      ((volume (ball (0 : Space d) (r / 2))).toReal * (f 0).re / (𝓕 (⇑f) 0).re) :=
  spherePackingDensity_le_of_cohnElkies hr f hf hFf hF0

/-- info: 'MathlibExt.Geometry.PackingDensityAnyDim.upperDensity_le_of_isPeriodic_cohnElkies'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperDensity_le_of_isPeriodic_cohnElkies

/-- info: 'MathlibExt.Geometry.PackingDensityAnyDim.periodicApproximation_holds' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms periodicApproximation_holds

/-- info: 'MathlibExt.Geometry.PackingDensityAnyDim.spherePackingDensity_le_of_cohnElkies'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spherePackingDensity_le_of_cohnElkies

end

end MathlibExtTest.Geometry.PackingDensityAnyDim
