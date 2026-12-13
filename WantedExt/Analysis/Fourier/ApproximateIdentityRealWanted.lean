/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Approximate identities and Fejér means on `ℝ` in `L¹`

Two results from Section 1 (Fourier Integrals on `L²(ℝ)`) of the FourierAnalysis notes:

* `tendsto_eLpNorm_convolution_rescale_sub` (Theorem 4): for `K ∈ L¹(ℝ)` with `∫ K = 1` and
  `K_ε(x) = ε⁻¹ K(x / ε)`, `‖K_ε * f - f‖₁ → 0` as `ε → 0⁺` for every `f ∈ L¹(ℝ)`.
* `tendsto_eLpNorm_sub_fejerMean` (Theorem 3): for `f ∈ L¹(ℝ)`, the Fejér means
  `σ_N(x) = (1/2π) ∫_{-N}^{N} (1 - |ξ/N|)⁺ f̂(ξ) e^{ixξ} dξ`, with the notes' transform
  `f̂(ξ) = ∫ f(y) e^{-iyξ} dy` (Mathlib's `𝓕 f (ξ / 2π)`), converge to `f` in `L¹`.
-/
module

public import MathlibExt.Analysis.Fourier.ApproximateIdentityReal
