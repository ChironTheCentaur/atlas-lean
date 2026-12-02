/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.MagnetizationBetaOneEighth
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.MagnetizationBetaOneEighth`

* Yang's closed form vanishes at and below `β_c` and is strictly between `0` and `1` above it.
* At `β = 1` (above `β_c ≈ 0.4407`) the magnetization is positive.
* The amplitude `2^{7/16}` lies in `(1, 2)`.
* The 2D exponents satisfy Rushbrooke and Josephson.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.MagnetizationBetaOneEighth

open StatMech.Onsager

-- No magnetization at the critical point, nor at infinite temperature.
example : yangMagnetization ons_betaC = 0 := yangMagnetization_eq_zero_of_le le_rfl
example : yangMagnetization 0 = 0 := yangMagnetization_eq_zero_of_le ons_betaC_pos.le

-- `β = 1` is in the ordered phase: `β_c = ½ log (1 + √2) < ½ log 3 < 1`.
example : 0 < yangMagnetization 1 := by
  apply yangMagnetization_pos
  unfold ons_betaC
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlog : Real.log (1 + Real.sqrt 2) < 2 := by
    have : Real.log (1 + Real.sqrt 2) < 1 + Real.sqrt 2 - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity)
        (ne_of_gt (by linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)]))
    linarith
  linarith

-- The amplitude `2^{7/16}` lies strictly between `1` and `2`.
example : 1 < yangAmplitude := Real.one_lt_rpow (by norm_num) (by norm_num)
example : yangAmplitude < 2 := by
  have : (2 : ℝ) ^ (7 / 16 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  simpa [yangAmplitude] using this

-- Rushbrooke and Josephson for the exact 2D exponents.
example : ising2DAlpha + 2 * ising2DBeta + ising2DGamma = 2 := ising2D_rushbrooke
example : 2 * ising2DNu = 2 - ising2DAlpha := ising2D_josephson

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.MagnetizationBetaOneEighth
