/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.SpecificHeatSharp
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpecificHeatSharp`

* At `β = β_c + 1/1000` the second derivative of the pressure is within `ons_sharpC` of
  `(8/π) log 1000`.
* `Φ''(3/2)` equals the single integral of the closed form.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.SpecificHeatSharp

open StatMech.Onsager Real

example :
    |deriv (deriv ons_pressure) (ons_betaC + 1 / 1000) - 8 / π * Real.log 1000| ≤ ons_sharpC := by
  have h := onsager_specific_heat_sharp_bound (β := ons_betaC + 1 / 1000) (by linarith)
    (by linarith)
  rwa [show 1 / (ons_betaC + 1 / 1000 - ons_betaC) = 1000 by ring] at h

example : onsPhi2 (3 / 2) = ∫ k in (-π)..π, ons_innerF2 (3 / 2) k :=
  onsPhi2_eq_integral_innerF2 (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.SpecificHeatSharp
