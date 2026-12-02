/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.SpecificHeatBelow
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.SpecificHeatBelow`

* Duality `Φ(1/2) = Φ(2) + 8π² log (1/2)`.
* At `β = β_c - 1/1000` the second derivative is within `ons_sharpCBelow` of `(8/π) log 1000`.
* The two-sided bound at `β = β_c + 1/1000`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.SpecificHeatBelow

open StatMech.Onsager Real

example : onsPhi (1 / 2) = onsPhi 2 + 8 * π ^ 2 * Real.log (1 / 2) := by
  have h := onsPhi_eq_dual (s := 1 / 2) (by norm_num) (by norm_num)
  rwa [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h

example :
    |deriv (deriv ons_pressure) (ons_betaC - 1 / 1000) - 8 / π * Real.log 1000| ≤
      ons_sharpCBelow := by
  have h := onsager_specific_heat_sharp_bound_below (β := ons_betaC - 1 / 1000) (by linarith)
    (by linarith)
  rwa [show 1 / (ons_betaC - (ons_betaC - 1 / 1000)) = 1000 by ring] at h

example :
    |deriv (deriv ons_pressure) (ons_betaC + 1 / 1000) - 8 / π * Real.log 1000| ≤
      ons_sharpC + ons_sharpCBelow := by
  have h := onsager_specific_heat_sharp_two_sided (β := ons_betaC + 1 / 1000) (by linarith)
    (by rw [add_sub_cancel_left, abs_of_pos (by norm_num)]; norm_num)
  rwa [add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000),
    one_div_one_div] at h

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.SpecificHeatBelow
