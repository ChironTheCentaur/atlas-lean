/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CosineKernel
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.CosineKernel`

* At `A = 5/4`, `√(A² - 1) = 3/4`, so `∫ 1/(A - cos k) = 8π/3` and
  `∫ 1/(A - cos k)² = 2π (5/4) / ((9/16)(3/4)) = 160π/27`.
* The first-derivative inner integral at `s = 1/2` (below the critical point) has its closed form.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.CosineKernel

open StatMech.Onsager

lemma sqrt_val : √((5 / 4 : ℝ) ^ 2 - 1) = 3 / 4 := by
  rw [show (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

example : ∫ k in (-Real.pi)..Real.pi, 1 / (5 / 4 - Real.cos k) = 8 * Real.pi / 3 := by
  rw [ons_integral_inv_sub_cos (by norm_num), sqrt_val]
  ring

example : ∫ k in (-Real.pi)..Real.pi, 1 / (5 / 4 - Real.cos k) ^ 2 = 160 * Real.pi / 27 := by
  rw [ons_integral_inv_sub_cos_sq (by norm_num), sqrt_val]
  ring

example (k₁ : ℝ) :
    ∫ k₂ in (-Real.pi)..Real.pi,
        (2 * (1 / 2 - 1) + (2 - Real.cos k₁ - Real.cos k₂)) /
          ((1 / 2 - 1) ^ 2 + 1 / 2 * (2 - Real.cos k₁ - Real.cos k₂)) =
      ons_innerF1 (1 / 2) k₁ :=
  ons_integral_innerF1 (by norm_num) (by norm_num) k₁

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.CosineKernel
