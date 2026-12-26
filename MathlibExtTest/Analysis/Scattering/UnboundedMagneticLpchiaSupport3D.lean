/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSupport3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-4c (Fourier support of a product; case (I) of d4). -/

example {u v : EuclideanSpace ℝ (Fin 3) → ℂ} (hu : Continuous u) (hu1 : Integrable u)
    (hFu : Integrable (𝓕 u)) (hv : Integrable v) (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (fun x => u x * v x) ξ = ∫ ζ, 𝓕 u ζ * 𝓕 v (ξ - ζ) :=
  fourier_mul_eq_integral hu hu1 hFu hv ξ

example {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {f h : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (scaleK (μ / 8) (l / 8) kB kB) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (((∫ y, ‖scaleK (μ / 8) (l / 8) kB kB y‖) * M) ^ 2) *
        ∫⁻ ξ in boxS (4 * μ) (4 * l), ‖𝓕 h ξ‖ₑ ^ 2 :=
  lintegral_box_lowmul_le hμ hl hf hfc hh hhc hM
