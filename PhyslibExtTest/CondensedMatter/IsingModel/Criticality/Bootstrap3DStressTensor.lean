/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensor
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensor`

* The functional is nonnegative on sample blocks inside each positivity window.
* The stress-tensor block data: `b_2(3, 2) = 1`, `ρ(1/2)³ ≥ 631/125000`, pair term `≥ 91`.
* The headline bounds `p_T c_0 ≤ 33` and `c_T / c_T^{free} ≥ 13/25`, and the free value `16`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensor

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap

-- Positivity windows at sample points: a scalar near the unitarity bound, one in `[1, 2]`,
-- the stress tensor itself, and a spin-6 block.
example : 0 ≤ (∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d (51 / 100) 0) (51 / 100) j) +
    (1 : ℝ) * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d (51 / 100) 0) (51 / 100 + 2) j) :=
  stressAlpha_scalar_pair_I1 (by norm_num) (by norm_num)

example : 0 ≤ ∑ j : Fin 3, stressAlpha j *
    radialBasisVec3D (51815 / 100000) (casimir3d (141 / 100) 0) (141 / 100 + 2 + 7) j :=
  stressAlpha_scalar_tail_I2 (by norm_num) (by norm_num) (by norm_num)

example : 0 ≤ ∑ j : Fin 3, stressAlpha j *
    radialBasisVec3D (51815 / 100000) (casimir3d 3 2) (3 + 2 + 0) j :=
  stressAlpha_spin2_tail le_rfl le_rfl

example : 0 ≤ (∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d 8 6) 8 j) +
    (1 : ℝ) * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 3, stressAlpha j *
      radialBasisVec3D (51815 / 100000) (casimir3d 8 6) (8 + 2) j) :=
  stressAlpha_spin4_pair (ℓ := 6) (by norm_num) (by norm_num)

-- Stress-tensor block data.
example : casimir3d_b2 3 2 = 1 := casimir3d_b2_three_two
example : (631 : ℝ) / 125000 ≤ radialPow 3 0 := radialPow_three_zero_ge
example : casimir3d_b2 1 0 = 1 := casimir3d_b2_one_zero

-- Free value: `cTRatioOverFree (1/2) 16 = 1`.
example : cTRatioOverFree (1 / 2) 16 = 1 := by norm_num [cTRatioOverFree]

-- Headline bounds.
example (S : Unitary3DCrossingSolution (51815 / 100000)) (iT : S.ι)
    (hℓ : S.ℓ iT = 2) (hΔ : S.Δ iT = 3) : S.p iT * (S.block iT).c 0 ≤ 33 :=
  bootstrap3d_stress_tensor_ope_bound S iT hℓ hΔ

example (S : Unitary3DCrossingSolution (51815 / 100000)) (iT : S.ι)
    (hℓ : S.ℓ iT = 2) (hΔ : S.Δ iT = 3) (hp : 0 < S.p iT) :
    (13 : ℝ) / 25 ≤ cTRatioOverFree (51815 / 100000) (S.p iT * (S.block iT).c 0) :=
  bootstrap3d_stress_tensor_cT_ratio_bound S iT hℓ hΔ hp

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensor
