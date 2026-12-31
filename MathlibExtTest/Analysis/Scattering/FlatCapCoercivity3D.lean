/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.FlatCapCoercivity3D

/-!
# Tests for `FlatCapCoercivity3D`
-/

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D

/-! ## Smoke tests -/

/-- `LensCapCoercivity` on an explicit cap that touches the outer sphere (`r = R = 1`, `d = 1`,
`η = 1/2`, `r₀ = 1/4`, `x₀ = e₂`), and the cap contains a ball, so it has positive measure. -/
example :
    let x₀ : E3 := EuclideanSpace.single 2 1
    LensCapCoercivity euclidG euclidDg (1 / 4) 1 x₀ 1 1 (1 / 2) ∧
      Metric.ball ((7 / 8 : ℝ) • x₀) (1 / 8) ⊆ lensCap x₀ 1 1 (1 / 2) ∧
      0 < volume (lensCap x₀ 1 1 (1 / 2)) := by
  intro x₀
  have hx : ‖x₀‖ = 1 := by simp [x₀]
  have hb : Metric.ball ((7 / 8 : ℝ) • x₀) (1 / 8) ⊆ lensCap x₀ 1 1 (1 / 2) := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have h1 : ‖(7 / 8 : ℝ) • x₀‖ = 7 / 8 := by rw [norm_smul, hx]; norm_num
    have h2 : ‖(15 / 8 : ℝ) • x₀‖ = 15 / 8 := by rw [norm_smul, hx]; norm_num
    have h3 := norm_le_norm_add_norm_sub' z ((7 / 8 : ℝ) • x₀)
    have h4 := norm_sub_norm_le ((15 / 8 : ℝ) • x₀) (z + (1 : ℝ) • x₀)
    have h5 : (15 / 8 : ℝ) • x₀ - (z + (1 : ℝ) • x₀) = -(z - (7 / 8 : ℝ) • x₀) := by module
    rw [h5, norm_neg] at h4
    exact ⟨by linarith, by linarith⟩
  exact ⟨lensCapCoercivity_euclid one_pos le_rfl hx zero_le_one (by norm_num) (by norm_num), hb,
    (Metric.measure_ball_pos volume _ (by norm_num)).trans_le (measure_mono hb)⟩

/-- The X-ray data of the constant `1` on a shell do not vanish. -/
example : ¬ ShellXRayVanishes euclidG euclidDg 1 2 (fun _ => 1) := fun h =>
  one_ne_zero (shell_xray_injective_euclid one_pos one_lt_two continuousOn_const h
    (EuclideanSpace.single 2 1) ⟨by simp, by simp⟩)

/-- Two continuous functions with the same integrals over all chords of a shell agree there. -/
example {f g : E3 → ℝ} (hf : ContinuousOn f (outerShell3D 1 2))
    (hg : ContinuousOn g (outerShell3D 1 2))
    (h : ShellXRayVanishes euclidG euclidDg 1 2 (fun z => f z - g z)) :
    EqOn f g (outerShell3D 1 2) := fun z hz =>
  sub_eq_zero.1 (shell_xray_injective_euclid one_pos one_lt_two (hf.sub hg) h z hz)

/-- The kernel lower bound fails for the zero cut-off, so `ψ` cannot be dropped from it. -/
example (h : ℝ) (z v : E3) : wK (fun _ => 0) (‖v‖ / √h) (depthDiff h z v) = 0 := by
  simp [wK]

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.integral_re_profM_freq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_re_profM_freq

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.lineForm_schwartz' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineForm_schwartz

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.lineForm_coercive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lineForm_coercive

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.form_eq_integral_freq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms form_eq_integral_freq

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.kernel_coercive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_coercive

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.chordIntegral_euclid_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordIntegral_euclid_of_lt

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.capForm_euclid_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capForm_euclid_of_le

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.capForm_eq_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capForm_eq_kernel

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.lensCapCoercivity_euclid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lensCapCoercivity_euclid

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapCoercivity3D.shell_xray_injective_euclid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shell_xray_injective_euclid
