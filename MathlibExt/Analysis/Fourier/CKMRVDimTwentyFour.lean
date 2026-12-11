/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

/-!
# CKMRV radial Fourier interpolation in dimension 24 (in progress)

Target: `ckmrv_dimTwentyFour : CKMRV 24 2`, Cohn–Kumar–Miller–Radchenko–Viazovska,
*Universal optimality of the `E₈` and Leech lattices and interpolation formulas*,
Ann. of Math. 196 (2022), Theorem 1.9, in dimension `24` (sampling from radius `2`, `k₀ = 2`).

This module currently holds the dimension-`24` reduction to generating data:
`ckmrv_dimTwentyFour_of_generatingData` derives `CKMRV 24 2` from `+1` and `-1`
`GeneratingData 24 2 ε`. What remains is to build that data from the weight-`12`, `k₀ = 2`
modular kernels (workpack T4-P7d-1, `CKMRVDimTwentyFourKernels`): Fourier `±1`-eigen
Schwartz families `a_k, b_k` (`k ≥ 2`) with polynomial seminorm growth, whose generating
series reproduces the samples of `e^{πiτ‖x‖²}` at `√(2m)`, `m ≥ 2`, above some height and
satisfies the `S`-law `F(it) + ε t^{-12} F(i/t) = g_t + ε t^{-12} g_{1/t}` on the imaginary
axis. `functional_iff_zpow` restates that `S`-law with the integer power `t^{-12}`.
-/

@[expose] public section

open Complex
open scoped Real FourierTransform SchwartzMap

namespace MathlibExt.Analysis.Fourier.CKMRVDimTwentyFour

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.RadialGaussianDensity
open MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

/-- In dimension `24` the Gaussian Fourier factor `t^{-n/2}` is the integer power `t^{-12}`. -/
theorem ofReal_cpow_neg_twelve (t : ℝ) :
    (t : ℂ) ^ (-((24 : ℕ) : ℂ) / 2) = (t : ℂ) ^ (-12 : ℤ) := by
  rw [show -((24 : ℕ) : ℂ) / 2 = ((-12 : ℤ) : ℂ) by push_cast; norm_num, cpow_intCast]

/-- The dimension-`24` `S`-law with the integer power `t^{-12}`: the `functional` field of
`GeneratingData 24 2 ε` holds exactly when this identity holds. -/
theorem functional_iff_zpow {ε : ℂ} (F G : ℝ → EuclideanSpace ℝ (Fin 24) → ℂ) :
    (∀ (t : ℝ), 0 < t → ∀ x, F t x + ε * (t : ℂ) ^ (-((24 : ℕ) : ℂ) / 2) * F t⁻¹ x =
        G t x + ε * (t : ℂ) ^ (-((24 : ℕ) : ℂ) / 2) * G t⁻¹ x) ↔
      (∀ (t : ℝ), 0 < t → ∀ x, F t x + ε * (t : ℂ) ^ (-12 : ℤ) * F t⁻¹ x =
        G t x + ε * (t : ℂ) ^ (-12 : ℤ) * G t⁻¹ x) := by
  simp only [ofReal_cpow_neg_twelve]

/-- **CKMRV in dimension 24 from generating data.** `+1` and `-1` generating data on `ℝ²⁴`
sampled from `k₀ = 2` (radius `2`) give `CKMRV 24 2`. -/
theorem ckmrv_dimTwentyFour_of_generatingData (Dpos : GeneratingData 24 2 1)
    (Dneg : GeneratingData 24 2 (-1)) : CKMRV 24 2 :=
  ckmrv_of_generatingData (by norm_num) Dpos Dneg

end MathlibExt.Analysis.Fourier.CKMRVDimTwentyFour
