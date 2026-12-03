/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorUniform
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorUniform`

* The strip contains the free point `Δ_σ = 1/2`, the benchmark `51815/100000` and the far end
  `5188/10000`; the functional is nonnegative on sample blocks at those points.
* The stress-tensor data: the paired term is at least `1` and the identity value is `≤ 0` on the
  strip.
* The headline bounds `p_T c_0 ≤ (512/7) Δ_σ²` and `c_T / c_T^{free} ≥ 7/8` on the strip, the
  combined gap-and-`c_T` statement, and the Ising band.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorUniform

open StatMech.Ising.Criticality.Bootstrap3D StatMech.Ising.Criticality.Bootstrap

private lemma lo_half : uniformStripLo ≤ (1 / 2 : ℝ) := by unfold uniformStripLo; norm_num
private lemma hi_half : (1 / 2 : ℝ) ≤ uniformStripHi := by unfold uniformStripHi; norm_num
private lemma lo_bench : uniformStripLo ≤ (51815 / 100000 : ℝ) := by
  unfold uniformStripLo; norm_num
private lemma hi_bench : (51815 / 100000 : ℝ) ≤ uniformStripHi := by
  unfold uniformStripHi; norm_num
private lemma lo_end : uniformStripLo ≤ (5188 / 10000 : ℝ) := by unfold uniformStripLo; norm_num
private lemma hi_end : (5188 / 10000 : ℝ) ≤ uniformStripHi := by unfold uniformStripHi; norm_num

-- Positivity at sample blocks, at both ends of the strip.
example : 0 ≤ (∑ j : Fin 10, stuAlpha j *
      radialBasisVec3D7 (1 / 2) (casimir3d (501 / 1000) 0) (501 / 1000) j) +
    casimir3d_b2 (501 / 1000) 0 * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 10, stuAlpha j *
      radialBasisVec3D7 (1 / 2) (casimir3d (501 / 1000) 0) (501 / 1000 + 2) j) :=
  stu_scalar_pair lo_half hi_half (by norm_num)

example : 0 ≤ ∑ j : Fin 10, stuAlpha j *
    radialBasisVec3D7 (5188 / 10000) (casimir3d 3 2) (3 + 2 + 0) j :=
  stu_spin2_tail lo_end hi_end le_rfl le_rfl

example : 0 ≤ (∑ j : Fin 10, stuAlpha j *
      radialBasisVec3D7 (5188 / 10000) (casimir3d 10 8) 10 j) +
    1 * rhoCoord (1 / 2) ^ 2 * (∑ j : Fin 10, stuAlpha j *
      radialBasisVec3D7 (5188 / 10000) (casimir3d 10 8) (10 + 2) j) :=
  stu_spin6_pair lo_end hi_end (ℓ := 8) (by norm_num) (by norm_num)

-- Stress-tensor data on the strip.
example : 1 ≤ stuM ((51815 / 100000 : ℝ) - 1 / 2) := stuM_ge_one lo_bench hi_bench
example : stuIval ((1 / 2 : ℝ) - 1 / 2) ≤ 0 := stuIval_nonpos lo_half hi_half
example : radialPow 3 0 = 99 - 70 * Real.sqrt 2 := stu_radialPow_three_zero_eq

-- `7/8` sits below the single-point `Λ = 7` value `9/10` and above the `Λ = 3` value `13/25`.
example : (13 : ℝ) / 25 < 7 / 8 ∧ (7 : ℝ) / 8 < 9 / 10 := by norm_num

-- Headline bounds at the three sample points.
example (S : Unitary3DCrossingSolution7 (1 / 2)) (iT : S.ι)
    (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) (hp : 0 < S.weight iT) :
    (7 : ℝ) / 8 ≤ cTRatioOverFree (1 / 2) (S.weight iT * (S.block iT).c 0) :=
  bootstrap3d_lambda7_uniform_cT_ratio_bound lo_half hi_half S iT hℓ hΔ hp

example (S : Unitary3DCrossingSolution7 (51815 / 100000)) (iT : S.ι)
    (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) :
    S.weight iT * (S.block iT).c 0 ≤ 512 / 7 * (51815 / 100000 : ℝ) ^ 2 :=
  bootstrap3d_lambda7_uniform_stress_tensor_ope_bound lo_bench hi_bench S iT hℓ hΔ

example (S : Unitary3DCrossingSolution7 (5188 / 10000)) :
    (∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (38 : ℝ) / 25 ∧ 1 / (3 - S.dim i) < (25 : ℝ) / 37) ∧
      ∀ iT : S.ι, S.spin iT = 2 → S.dim iT = 3 → 0 < S.weight iT →
        (7 : ℝ) / 8 ≤ cTRatioOverFree (5188 / 10000) (S.weight iT * (S.block iT).c 0) :=
  bootstrap3d_lambda7_uniform_strip_gap_and_cT lo_end hi_end S

example (S : Unitary3DCrossingSolution7 (5181489 / 10000000)) (iT : S.ι)
    (hℓ : S.spin iT = 2) (hΔ : S.dim iT = 3) (hp : 0 < S.weight iT) :
    (7 : ℝ) / 8 ≤ cTRatioOverFree (5181489 / 10000000) (S.weight iT * (S.block iT).c 0) :=
  bootstrap3d_lambda7_ising_band_cT_ratio_bound (by norm_num) S iT hℓ hΔ hp

end PhyslibExtTest.CondensedMatter.IsingModel.Criticality.Bootstrap3DStressTensorUniform
