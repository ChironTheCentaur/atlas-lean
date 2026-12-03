/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorB4
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorB4`

* The cleared `b_2`, `b_4` denominators at a sample spin-`2` dimension.
* The stress-tensor data: `ρ(1/2)³ ≥ 50506334 / 10¹⁰` and the triple term `≥ 292559 / 10000`,
  and the tail of the stress tensor's own block.
* The headline bounds `p_T c_0 ≤ 188/10` and `c_T / c_T^{free} ≥ 913/1000`, and that `913/1000`
  improves the `b_2`-only `Λ = 7` value `9/10`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorB4

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap

-- Cleared denominators at `Δ = 4`, `ℓ = 2`.
example : casimir3d_b4 4 2 * stbQsp 4 2 = stbQspB4 4 2 := by
  have h := casimir3d_b4_mul_stbQsp (D := 4) (ℓ := 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

example : 0 < stbQsp 4 2 := by
  have h := stbQsp_pos (D := 4) (ℓ := 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

-- Stress-tensor data.
example : (50506334 : ℝ) / 10000000000 ≤ radialPow 3 0 := stb_radialPow_three_zero_ge

example : 0 ≤ ∑ j : Fin 10, stbAlpha j *
    radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 6 + 0) j :=
  stb_spin2_tail le_rfl le_rfl

example : (292559 : ℝ) / 10000 ≤ (∑ j : Fin 10, stbAlpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) 3 j) +
    1 * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 10, stbAlpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 2) j) +
    1 * rhoCoord (1 / 2) ^ 4 * (∑ j : Fin 10, stbAlpha j *
      radialBasisVec3D7 ising3dDeltaSigma (casimir3d 3 2) (3 + 4) j) :=
  stbAlpha_T_triple_ge

-- `913/1000` improves the `b_2`-only `Λ = 7` bound `9/10`.
example : (9 : ℝ) / 10 < 913 / 1000 := lambda7_b4_cT_gt_base

-- Headline bounds.
example (S : Unitary3DCrossingSolution7B4 ising3dDeltaSigma) (iT : S.ι)
    (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) : S.weight iT * (S.block iT).c 0 ≤ 188 / 10 :=
  bootstrap3d_lambda7_b4_stress_tensor_ope_bound S iT hℓ hΔ

example (S : Unitary3DCrossingSolution7B4 ising3dDeltaSigma) (iT : S.ι)
    (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) (hp : 0 < S.weight iT) :
    (913 : ℝ) / 1000 ≤ cTRatioOverFree (51815 / 100000) (S.weight iT * (S.block iT).c 0) :=
  bootstrap3d_lambda7_b4_stress_tensor_cT_ratio_bound S iT hℓ hΔ hp

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorB4
