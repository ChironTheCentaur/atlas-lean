/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorLambda7
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorLambda7`

* The functional is nonnegative on sample blocks: a scalar just above `Δ = 1/2`, the stress
  tensor's own tail, spin `4` and a spin-`8` pair from the all-spins sector.
* The stress-tensor data: `ρ(1/2)³ ≥ 50506334 / 10¹⁰` and pair term `≥ 266339 / 10000`.
* The headline bounds `p_T c_0 ≤ 1905/100` and `c_T / c_T^{free} ≥ 9/10`, and that `9/10`
  improves the `Λ = 3` value `13/25`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorLambda7

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap

-- Positivity at sample blocks.
example : 0 ≤ (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d (501 / 1000) 0) (501 / 1000) j) +
    casimir3d_b2 (501 / 1000) 0 * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d (501 / 1000) 0) (501 / 1000 + 2) j) :=
  st7_scalar_pair (by norm_num)

example : 0 ≤ ∑ j : Fin 10, st7Alpha j *
    radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 2 + 0) j :=
  st7_spin2_tail le_rfl le_rfl

example : 0 ≤ (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 6 4) 6 j) +
    casimir3d_b2 6 4 * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 6 4) (6 + 2) j) :=
  st7_spin4_pair (by norm_num)

example : 0 ≤ (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 10 8) 10 j) +
    1 * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 10 8) (10 + 2) j) :=
  st7_spin6_pair (ℓ := 8) (by norm_num) (by norm_num)

-- Stress-tensor data.
example : (50506334 : ℝ) / 10000000000 ≤ radialPow 3 0 := st7_radialPow_three_zero_ge

example : (266339 : ℝ) / 10000 ≤ (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) 3 j) +
    1 * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 10, st7Alpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 2) j) :=
  st7Alpha_T_pair_ge

-- `9/10` improves the `Λ = 3` bound `13/25`.
example : (13 : ℝ) / 25 < 9 / 10 := by norm_num

-- Headline bounds.
example (S : Unitary3DCrossingSolution7 ising3dDeltaSigma) (iT : S.ι)
    (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) : S.weight iT * (S.block iT).c 0 ≤ 1905 / 100 :=
  bootstrap3d_lambda7_stress_tensor_ope_bound S iT hℓ hΔ

example (S : Unitary3DCrossingSolution7 ising3dDeltaSigma) (iT : S.ι)
    (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) (hp : 0 < S.weight iT) :
    (9 : ℝ) / 10 ≤ cTRatioOverFree (51815 / 100000) (S.weight iT * (S.block iT).c 0) :=
  bootstrap3d_lambda7_stress_tensor_cT_ratio_bound S iT hℓ hΔ hp

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorLambda7
