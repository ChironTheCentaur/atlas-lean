/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaMid3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-4d (case (II) of d4, middle plane frequencies). -/

example {κ : ℝ} (hκ : 0 < κ) {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {M : ℝ≥0∞} (hM : ∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M)
    (a b : ℝ) :
    ∫⁻ s, ‖planeConv (lpK κ) f (lpt s a b)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * κ) * (∫⁻ t, ‖kB t‖ₑ ^ 2) * (∫⁻ t, ‖kB t‖ₑ) ^ 2 *
        (ENNReal.ofReal ((2 / (π * κ)) ^ 2) * M) :=
  lintegral_line_lpK_le hκ hf hfc hM a b

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ l κ : ℝ}, 0 < μ → 0 < l → 0 < κ →
    μ ≤ 8 * κ → κ ≤ 8 * l → ∀ {f h : EuclideanSpace ℝ (Fin 3) → ℂ}, ContDiff ℝ ∞ f →
    HasCompactSupport f → ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M : ℝ≥0∞},
    (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (lpK κ) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * μ / κ) * M * ∫⁻ ξ in boxS (20 * κ) (34 * l), ‖𝓕 h ξ‖ₑ ^ 2 :=
  lintegral_box_midmul_le
