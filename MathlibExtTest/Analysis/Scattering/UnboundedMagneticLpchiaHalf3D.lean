/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaHalf3D

open MeasureTheory Real
open scoped ENNReal FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-4f (d4 summed over the boxes `i ≤ j`). -/

abbrev R3' := EuclideanSpace ℝ (Fin 3)

example (shell : ℝ → Set R3') : HighCase shell ↔

  ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ l κ : ℝ}, 0 < μ → 0 < l →
    8 * μ ≤ κ → 8 * l ≤ κ → ∀ {f h : R3' → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (lpK κ) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * μ * l / κ ^ 2) * M * ∫⁻ ξ in shell κ, ‖𝓕 h ξ‖ₑ ^ 2 := Iff.rfl

example {σ : ℝ} (hσ : 0 < σ) {shell : ℝ → Set R3'}
    (hsh : ∀ κ, MeasurableSet (shell κ)) (hIII : HighCase shell) {w : R3' → ℝ}
    (hWI : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3',
      ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        (boxS (4 * 2 ^ q.1) (4 * 2 ^ q.2)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3',
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 + 5 then (1 : ℝ≥0∞) else 0) *
        ((q.2.1 : ℝ≥0∞) + 6) * ((2 : ℝ≥0∞) ^ (q.2.1 + q.2.2))⁻¹ *
        (boxS (5 * 2 ^ q.2.2) (34 * 2 ^ q.2.1)).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η))
    (hWIII : ∃ C : ℝ, 0 ≤ C ∧ ∀ η : R3',
      ∑' q : ℕ × ℕ × ℕ, (if q.1 ≤ q.2.1 then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal ((2 : ℝ) ^ (σ * q.2.2)) * ((2 : ℝ≥0∞) ^ (2 * (q.2.1 + q.2.2)))⁻¹ *
        (shell (2 ^ (q.2.1 + 4 + q.2.2))).indicator (fun _ => (1 : ℝ≥0∞)) η ≤
      ENNReal.ofReal (C * w η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f h : R3' → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M0 : ℝ}, (∀ x, ‖f x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
      ∑' q : ℕ × ℕ, (if q.1 ≤ q.2 then (1 : ℝ≥0∞) else 0) * ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
          ∫⁻ ξ in boxS (2 ^ q.1) (2 ^ q.2), ‖𝓕 (fun x => f x * h x) ξ‖ₑ ^ 2 ≤
        (ENNReal.ofReal (C * M0 ^ 2) + ENNReal.ofReal C * M) *
          ∫⁻ η, ENNReal.ofReal (w η) * ‖𝓕 h η‖ₑ ^ 2 :=
  halfsum_le hσ hsh hIII hWI hWII hWIII
