/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeMoment3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal

/-! Statement freeze for MS8-G5a (weighted `L²` translation differences). -/

example (f : R3 → ℂ) (z : R3) : trD2 f z = ∫⁻ a, ‖f (a - z) - f a‖ₑ ^ (2 : ℝ) := rfl

example {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → (∀ x, R < ‖x‖ → f x = 0) →
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ (-(3 + 2 * s'))) * trD2 f z ≤ C * slobNorm s f ^ (2 : ℝ) :=
  exists_lintegral_trD2_le hs' hss R

example {f : R3 → ℂ} (hf : Measurable f) {R : ℝ} (hs : ∀ x, R < ‖x‖ → f x = 0) {z : R3}
    (hz : ‖z‖ ≤ 1) :
    trD2 f z ≤ volume (closedBall (0 : R3) (R + 1)) ^ (1 / 3 : ℝ) * trD f z ^ (2 / 3 : ℝ) :=
  trD2_le_near hf hs hz
