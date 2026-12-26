/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeFourier3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Metric Real
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.PDE.FractionalCalderonGSU
open scoped ENNReal FourierTransform

/-! Statement freeze for MS8-G5b (the Fourier moment bound for MS7). -/

example {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs'1 : s' < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → Integrable f →
      (∀ x, R < ‖x‖ → f x = 0) →
        ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 f k‖ₑ ^ (2 : ℝ) ≤
          C * slobNorm s f ^ (2 : ℝ) :=
  exists_lintegral_moment_le hs' hss hs'1 R

example {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {f : R3 → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    ∫⁻ k, ENNReal.ofReal ((2 * π * ‖k‖) ^ (2 * σ)) * ‖𝓕 f k‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (fractionalLaplacianConst 3 σ / 2) *
        ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * σ))) * ∫⁻ x, ‖f (x - z) - f x‖ₑ ^ (2 : ℝ) :=
  lintegral_symbol_fourier_eq hσ0 hσ1 hf1 hf2

example (f : R3 → ℂ) (k : R3) : 𝓕 f k = ∫ x, Real.fourierChar (-(inner ℝ x k)) • f x := rfl
