/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaDecomp3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-4e (per-box decomposition of d4). -/

example {σ : ℝ} (hσ : 0 < σ) {i j : ℕ} (hij : i ≤ j) {f h : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    ∫⁻ ξ in S, ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
      3 * (∫⁻ ξ in S, ‖𝓕 (fun x => cutS (2 ^ i / 8) f x * h x) ξ‖ₑ ^ 2) +
      3 * ((j + 6 - i : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range (j + 6 - i),
        (∫⁻ ξ in S, ‖𝓕 (fun x => planeConv (lpK (2 ^ (i + k) / 4)) f x * h x) ξ‖ₑ ^ 2) +
      3 * ENNReal.ofReal (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∑' r : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (σ * r)) *
        ∫⁻ ξ in S, ‖𝓕 (fun x => planeConv (lpK (2 ^ (j + 4 + r))) f x * h x) ξ‖ₑ ^ 2 :=
  lintegral_box_decomp_le hσ hij hf hfc hh hhc S

example {μ l a b : ℝ} (hμ : 0 < μ) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (haμ : a ≤ μ / 8) (hbl : b ≤ l / 8) {f h : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (scaleK a b kB kB) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (((∫ y, ‖scaleK a b kB kB y‖) * M) ^ 2) *
        ∫⁻ ξ in boxS (4 * μ) (4 * l), ‖𝓕 h ξ‖ₑ ^ 2 :=
  lintegral_box_lowmul_le' hμ hl ha hb haμ hbl hf hfc hh hhc hM
