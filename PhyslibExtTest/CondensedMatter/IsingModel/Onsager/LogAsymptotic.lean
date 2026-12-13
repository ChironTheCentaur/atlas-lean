/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.LogAsymptotic
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.LogAsymptotic`

* The kernel `∫_{-π}^{π} dk / √(k² + 1) = 2 arsinh π`.
* At `ε = 1/2` the single integral is within the explicit constant of `8π log 2`.
* At `ε = 1/2` the first-derivative single integral is within `4π² + 6π(8π + 4)` of `4π²`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.LogAsymptotic

open StatMech.Onsager Real

example : ∫ k in (-π)..π, 1 / √(k ^ 2 + 1) = 2 * Real.arsinh π := by
  rw [ons_integral_inv_sqrt_sq_add one_pos, Real.sqrt_one, div_one]

example :
    |(∫ k in (-π)..π, ons_innerF2 (1 + 1 / 2) k) - 8 * π * Real.log 2| ≤
      4 * π ^ 2 + 4 * π * (8 * π + 2) + 28 * π * (8 * π + 4) + 1152 * π := by
  have h := ons_integral_innerF2_log_bound (ε := 1 / 2) (by norm_num) (by norm_num)
  rwa [one_div_one_div] at h

example :
    |(∫ k in (-π)..π, ons_innerF1 (1 + 1 / 2) k) - 4 * π ^ 2| ≤
      4 * π ^ 2 + 6 * π * (8 * π + 4) :=
  ons_integral_innerF1_bound (by norm_num) (by norm_num)

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.LogAsymptotic
