/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge`

* At `β = 1` (above `β_c ≈ 0.4407`) the McCoy–Wu parameters lie in `(0, 1)`, the symbol's
  log-coefficients are in the Krein algebra, and the Szegő ratio is Yang's `1 - sinh⁻⁴ 2`.
* The coefficient `c_1 = (α₂ - α₁)/2` and the antisymmetry `c_{-n} = -c_n`.
* The bridge and the lattice exponent, stated with their named hypotheses.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge

open StatMech.Onsager Filter Topology

lemma one_gt_betaC : ons_betaC < 1 := by
  unfold ons_betaC
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlog : Real.log (1 + Real.sqrt 2) < 2 := by
    have : Real.log (1 + Real.sqrt 2) < 1 + Real.sqrt 2 - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity)
        (ne_of_gt (by linarith [Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num)]))
    linarith
  linarith

-- The parameters at `β = 1`.
example : 0 < yangA1 1 ∧ yangA1 1 < 1 ∧ 0 < yangA2 1 ∧ yangA2 1 < 1 :=
  let P := yangParams_of_lt one_gt_betaC
  ⟨P.a1_pos, P.a1_lt, P.a2_pos, P.a2_lt⟩

-- `z = tanh β`.
example : yangZ 1 = Real.tanh 1 := yangZ_eq_tanh 1

-- Krein algebra at `β = 1`.
example : Summable (fun k => ‖yangLogCoeff 1 k‖) := summable_norm_yangLogCoeff one_gt_betaC
example : Summable (fun k : ℤ => |(k : ℝ)| * ‖yangLogCoeff 1 k‖ ^ 2) :=
  summable_abs_mul_norm_sq_yangLogCoeff one_gt_betaC

-- The Szegő ratio at `β = 1` is `1 - sinh⁻⁴ 2`.
example : yangSzegoRatio 1 = 1 - (Real.sinh 2)⁻¹ ^ 4 := by
  rw [yangSzegoRatio_eq one_gt_betaC, yangMagEighth]; norm_num

-- `c_0 = 0`, `c_1 = (α₂ - α₁)/2`, `c_{-3} = -c_3`.
example : yangLogCoeff 1 0 = 0 := yangLogCoeff_zero 1
example : yangLogCoeff 1 1 = (((yangA2 1 - yangA1 1) / 2 : ℝ) : ℂ) := by
  have := yangLogCoeff_nat 1 1
  simp only [Nat.cast_one, yangCoeffNat, pow_one, mul_one] at this
  exact this
example : yangLogCoeff 1 (-3) = -yangLogCoeff 1 3 := by
  have h1 := yangLogCoeff_neg_nat 1 3
  have h2 := yangLogCoeff_nat 1 3
  push_cast at h1 h2
  rw [h1, h2]

-- The Szegő constant is the square of Yang's closed form.
example : Complex.exp (∑' k : ℕ, ((k : ℂ) + 1) * yangLogCoeff 1 (k + 1)
    * yangLogCoeff 1 (-((k : ℤ) + 1))) = ((yangMagnetization 1 ^ 2 : ℝ) : ℂ) :=
  yangSzegoConstant_eq one_gt_betaC

-- The bridge at `β = 1`, with its three named hypotheses.
example (hS : StrongSzegoTheorem) (hT : McCoyWuToeplitzIdentity 1)
    (hC : PlusStateRowClustering 1) :
    StatMech.Ising.magnetization 2 1 = yangMagnetization 1 :=
  ising2D_magnetization_eq_yang one_gt_betaC hS hT hC

-- The lattice exponent, conditional on the named hypotheses.
example (H : YangLatticeHypotheses) :
    Tendsto (fun β => StatMech.Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
      (𝓝[>] ons_betaC) (𝓝 yangAmplitude) :=
  ising2D_magnetization_div_rpow_tendsto H

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationBridge
