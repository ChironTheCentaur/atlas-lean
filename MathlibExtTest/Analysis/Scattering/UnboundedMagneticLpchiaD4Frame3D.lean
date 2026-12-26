/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaD4Frame3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-4i (d4 against Haberman's `N_σ`, in a frame). -/

example (V : R3 ≃ₗᵢ[ℝ] R3) (s : ℝ) (h : R3 → ℂ) :
    habNs V s h = ∫⁻ ξ, ENNReal.ofReal (habNsWt V s ξ) * ‖𝓕 h ξ‖ₑ ^ 2 := rfl

example {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3), V (ev 0) = F.e1 → V (ev 1) = F.e2 →
      ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M0 : ℝ}, (∀ x, ‖f x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (fun y => dbarE F f (V y)) (hgt b) ≤ M) →
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxSet F q, ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
        (ENNReal.ofReal (C * M0 ^ 2) + ENNReal.ofReal C * M) * (2 * habNs V σ h) :=
  lpchia_d4_le hσ hσ1
