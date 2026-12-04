/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardCasimir

/-! Tests: the spinning Ward–Casimir recursion and the reduction of `HRWardCompletenessSpin`
(P39-C4b). -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardCasimir

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap3D.VermaSpin
open StatMech.Ising.Criticality.Bootstrap3D.VermaPoly

/-- The spin-`2` recursion at `Δ = 7/2` and an arbitrary point, any level. -/
example (x : Fin 3 → ℝ) (k : ℤ) :
    cQS (ℓ := 2) (7 / 2) x k - cE1 x * cQS (ℓ := 2) (7 / 2) x (k - 2) +
        cE2 x * cQS (ℓ := 2) (7 / 2) x (k - 4) - cE3 x * cQS (ℓ := 2) (7 / 2) x (k - 6) =
      cf x (padZ (sMS (ℓ := 2) (7 / 2) x) (k - 2)) +
      cf x ((aM x - cE1 x • 1) * padZ (sMS (ℓ := 2) (7 / 2) x) (k - 4)) +
      cf x ((aM x ^ 2 - cE1 x • aM x + cE2 x • 1) * padZ (sMS (ℓ := 2) (7 / 2) x) (k - 6)) :=
  wardCasimirSpin_recursion (by norm_num) x k

/-- The quadratic Casimir on a level-`3` spin-`4` state. -/
example (u : W 4) (hu : u ∈ lvl 4 3) :
    ∑ μ : Fin 3, xW μ (kP 6 μ u) =
      (2 * (3 : ℕ) * (6 + (3 : ℕ) - 1) - (3 : ℕ) * ((3 : ℕ) + 1) - (4 : ℕ) * ((4 : ℕ) + 1) : ℝ) • u -
        (1 / 2 : ℝ) • casW u :=
  sum_xW_kP (by norm_num) hu

/-- The addition theorem gives the pinned Prop at spin `2`. -/
example (hA : SpinWardAddition 2) : HRWardCompletenessSpin 2 :=
  hrWardCompletenessSpin_of_addition (by decide) hA

/-- ... and `RadialGegenbauerPositivity 4`. -/
example (hA : SpinWardAddition 4) : RadialGegenbauerPositivity 4 :=
  radialGegenbauerPositivity_of_addition (by norm_num) hA

/-- `ψ₀(e₃) ≠ 0` at spin `6`. -/
example : ward0 (ℓ := 6) e3 ≠ 0 := ward0_e3_ne_zero (by decide)

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DHRSpinningWardCasimir
