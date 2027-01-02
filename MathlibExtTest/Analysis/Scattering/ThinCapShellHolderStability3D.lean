/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D`

* Axiom guards (`#guard_msgs #print axioms`) for every main stability theorem.
* Concrete instantiations on two curved non-flat metrics on the shell `1/2 ≤ ‖x‖ ≤ 2`:
  - `G(x) = (1 + x₀² / 50) |dx|²` (curved conformal),
  - `H(x)(a, b) = ⟨a, b⟩ + (x₀² / 50) a₁ b₁` (curved non-conformal anisotropic).
* Batched `fail_if_success` signature-mismatch controls verifying that strict sphere convexity
  (`3/(2c₀) M R < 1`) and the explicit exponent `3 / 56` are enforced by the theorem signature.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.ThinCapShellHolderStability3D

open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.abs_capForm_le_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_capForm_le_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.sq_le_rpow_of_exp_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_le_rpow_of_exp_family

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.cap_cone_bound_of_shell_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_cone_bound_of_shell_bound

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.cap_cone_bound_at_outer_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_cone_bound_at_outer_sphere

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.single_cap_holder_of_cone_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_cap_holder_of_cone_bound

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.local_holder_stability_at_boundary_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_holder_stability_at_boundary_point

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.outer_collar_holder_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_collar_holder_stability

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.shell_peeling_step_holder_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_peeling_step_holder_stability

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.global_holder_stability_of_uniform_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_holder_stability_of_uniform_step

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapShellHolderStability3D.global_uniform_stability_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_uniform_stability_of_lipschitz

/-! ## Concrete curved witnesses (`G` conformal, `H` anisotropic) -/

set_option maxSynthPendingDepth 3

noncomputable abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1
noncomputable abbrev px : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0
noncomputable abbrev B₀ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

/-- Curved non-flat conformal metric `(1 + x₀² / 50) |dx|²`. -/
noncomputable def G (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := (1 + x 0 ^ 2 / 50) • B₀

lemma G_apply (x a b : E3) : G x a b = (1 + x 0 ^ 2 / 50) * inner ℝ a b := rfl

lemma hasFDerivAt_G (x : E3) : HasFDerivAt G (((x 0 / 25) • px).smulRight B₀) x := by
  have h1 : HasFDerivAt (fun x : E3 => 1 + x 0 ^ 2 / 50) ((x 0 / 25) • px) x := by
    have h := (((px.hasFDerivAt (x := x)).pow 2).mul_const (1 / 50 : ℝ)).const_add 1
    convert h using 1
    · ext y; simp [div_eq_mul_inv]
    · ext y; simp; ring
  exact h1.smul_const B₀

lemma metricDeriv_G (x a b u : E3) :
    metricDeriv G x a b u = x 0 / 25 * (u 0 * inner ℝ a b) := by
  rw [metricDeriv_apply, (hasFDerivAt_G x).fderiv]
  exact mul_assoc (x 0 / 25) (u 0) (inner ℝ a b)

lemma smoothMetric_G : SmoothMetric G where
  smooth := by
    have h : ContDiff ℝ 3 fun x : E3 => 1 + x 0 ^ 2 / 50 :=
      contDiff_const.add ((px.contDiff.pow 2).div_const _)
    exact h.smul contDiff_const
  symm x u w := by rw [G_apply, G_apply, real_inner_comm]
  coercive x := ⟨1, one_pos, fun u => by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (x 0), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖u‖)]⟩

lemma abs_coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

lemma bounds_G (r₀ : ℝ) : CollarMetricBounds G (metricDeriv G) r₀ 2 1 2 (2 / 25) where
  symm x _ u w := smoothMetric_G.symm x u w
  cont := smoothMetric_G.smooth.continuous.continuousOn
  deriv x _ a b := (hasFDerivAt_metric_apply
    (hasFDerivAt_G x).differentiableAt a b).hasFDerivWithinAt
  lower x _ w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖w‖)]
  upper x hx w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    have h1 : x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le x 0).trans hx.2) 2
    nlinarith [sq_nonneg ‖w‖]
  deriv_bd x hx u v w := by
    rw [metricDeriv_G, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have h1 := (abs_coord_le x 0).trans hx.2
    have h2 := abs_coord_le w 0
    have h3 := abs_real_inner_le_norm u v
    calc _ ≤ 2 / 25 * (‖w‖ * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring

/-- Curved anisotropic non-conformal metric `dx₀² + (1 + x₀² / 50) dx₁² + dx₂²`. -/
noncomputable def Q₁ : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).smulRight (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)

noncomputable def H (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := B₀ + (x 0 ^ 2 / 50) • Q₁

lemma H_apply (x a b : E3) : H x a b = inner ℝ a b + x 0 ^ 2 / 50 * (a 1 * b 1) := rfl

lemma hasFDerivAt_H (x : E3) : HasFDerivAt H (((x 0 / 25) • px).smulRight Q₁) x := by
  have h1 : HasFDerivAt (fun x : E3 => x 0 ^ 2 / 50) ((x 0 / 25) • px) x := by
    have h := ((px.hasFDerivAt (x := x)).pow 2).mul_const (1 / 50 : ℝ)
    convert h using 1
    · ext y; simp [div_eq_mul_inv]
    · ext y; simp; ring
  have h : HasFDerivAt H
      (0 + ((x 0 / 25) • px).smulRight Q₁) x :=
    (hasFDerivAt_const B₀ x).add (h1.smul_const Q₁)
  simpa only [zero_add] using h

lemma metricDeriv_H (x a b u : E3) :
    metricDeriv H x a b u = x 0 / 25 * (u 0 * (a 1 * b 1)) := by
  rw [metricDeriv_apply, (hasFDerivAt_H x).fderiv]
  exact mul_assoc (x 0 / 25) (u 0) (a 1 * b 1)

lemma smoothMetric_H : SmoothMetric H where
  smooth := by
    have h : ContDiff ℝ 3 fun x : E3 => x 0 ^ 2 / 50 := (px.contDiff.pow 2).div_const _
    exact contDiff_const.add (h.smul contDiff_const)
  symm x u w := by rw [H_apply, H_apply, real_inner_comm, mul_comm (u 1)]
  coercive x := ⟨1, one_pos, fun u => by
    rw [H_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (u 1))]⟩

lemma bounds_H (r₀ : ℝ) : CollarMetricBounds H (metricDeriv H) r₀ 2 1 2 (2 / 25) where
  symm x _ u w := smoothMetric_H.symm x u w
  cont := smoothMetric_H.smooth.continuous.continuousOn
  deriv x _ a b := (hasFDerivAt_metric_apply
    (hasFDerivAt_H x).differentiableAt a b).hasFDerivWithinAt
  lower x _ w := by
    rw [H_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (w 1))]
  upper x hx w := by
    rw [H_apply, real_inner_self_eq_norm_sq]
    have h1 : x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le x 0).trans hx.2) 2
    have h2 : w 1 * w 1 ≤ ‖w‖ ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le w 1) 2
    nlinarith [sq_nonneg (x 0), sq_nonneg (w 1), sq_nonneg ‖w‖]
  deriv_bd x hx u v w := by
    rw [metricDeriv_H, abs_mul, abs_mul, abs_mul, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have h1 := (abs_coord_le x 0).trans hx.2
    have h2 := abs_coord_le w 0
    have h3 := abs_coord_le u 1
    have h4 := abs_coord_le v 1
    calc _ ≤ 2 / 25 * (‖w‖ * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring

/-- Local Hölder stability instantiated on curved conformal metric `G` at `2 • e₂ ∈ S₂`. -/
theorem local_holder_G :
    ∃ (δ C_stab : ℝ), 0 < δ ∧ 0 < C_stab ∧
      ∀ {f : E3 → ℝ} {M_f L E : ℝ},
        0 ≤ M_f → 0 ≤ L → 0 ≤ E →
        ContinuousOn f (outerShell3D (1 / 2) 2) →
        (∀ z ∈ outerShell3D (1 / 2) 2, |f z| ≤ M_f) →
        (∀ z₁ ∈ outerShell3D (1 / 2) 2, ∀ z₂ ∈ outerShell3D (1 / 2) 2,
          |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
        ShellXRayBound G (metricDeriv G) (1 / 2) 2 f E →
        ∀ z ∈ ball ((2 : ℝ) • ee 2) δ ∩ outerShell3D (1 / 2) 2,
          |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) :=
  local_holder_stability_at_boundary_point smoothMetric_G (by norm_num) (by norm_num)
    one_pos two_pos (by norm_num) (bounds_G _) (by norm_num)
    (by simp [norm_smul])

/-- Outer-collar Hölder stability instantiated on curved anisotropic metric `H`. -/
theorem outer_collar_holder_H :
    ∃ (σ C_stab : ℝ), 0 < σ ∧ (1 / 2 : ℝ) < 2 - σ ∧ 0 < C_stab ∧
      ∀ {f : E3 → ℝ} {M_f L E : ℝ},
        0 ≤ M_f → 0 ≤ L → 0 ≤ E →
        ContinuousOn f (outerShell3D (1 / 2) 2) →
        (∀ z ∈ outerShell3D (1 / 2) 2, |f z| ≤ M_f) →
        (∀ z₁ ∈ outerShell3D (1 / 2) 2, ∀ z₂ ∈ outerShell3D (1 / 2) 2,
          |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
        ShellXRayBound H (metricDeriv H) (1 / 2) 2 f E →
        ∀ z ∈ outerShell3D (2 - σ) 2,
          |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) :=
  outer_collar_holder_stability smoothMetric_H (by norm_num) (by norm_num)
    one_pos two_pos (by norm_num) (bounds_H _) (by norm_num)

/-- Global uniform stability instantiated on curved anisotropic metric `H`. -/
theorem global_uniform_H {M_f L : ℝ} (hL : 0 ≤ L) :
    ∀ ε > 0, ∃ δ > 0, ∀ {f : E3 → ℝ},
      ContinuousOn f (outerShell3D (1 / 2) 2) →
      (∀ z ∈ outerShell3D (1 / 2) 2, |f z| ≤ M_f) →
      (∀ z₁ ∈ outerShell3D (1 / 2) 2, ∀ z₂ ∈ outerShell3D (1 / 2) 2,
        |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
      ShellXRayBound H (metricDeriv H) (1 / 2) 2 f δ →
      ∀ z ∈ outerShell3D (1 / 2) 2, |f z| < ε :=
  global_uniform_stability_of_lipschitz smoothMetric_H (by norm_num) (by norm_num)
    one_pos two_pos (by norm_num) (bounds_H _) (by norm_num) hL

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellHolderStability3D.local_holder_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_holder_G

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellHolderStability3D.outer_collar_holder_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_collar_holder_H

/--
info: 'MathlibExtTest.Analysis.Scattering.ThinCapShellHolderStability3D.global_uniform_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_uniform_H

/-! ## Batched statement-mismatch negative controls -/

example : True := by
  -- Control 1: `outer_collar_holder_stability` requires strict sphere convexity `3/(2c₀) M R < 1`.
  fail_if_success
    have : ∀ {G : Form3D} {r₀ R c₀ C M : ℝ}, SmoothMetric G → 0 < r₀ → r₀ < R →
        0 < c₀ → 0 < C → 0 ≤ M → CollarMetricBounds G (metricDeriv G) r₀ R c₀ C M →
        ∃ (σ C_stab : ℝ), 0 < σ ∧ r₀ < R - σ ∧ 0 < C_stab ∧
          ∀ {f : E3 → ℝ} {M_f L E : ℝ}, 0 ≤ M_f → 0 ≤ L → 0 ≤ E →
            ContinuousOn f (outerShell3D r₀ R) →
            (∀ z ∈ outerShell3D r₀ R, |f z| ≤ M_f) →
            (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R,
              |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
            ShellXRayBound G (metricDeriv G) r₀ R f E →
            ∀ z ∈ outerShell3D (R - σ) R,
              |f z| ≤ C_stab * (1 + M_f + L) * E ^ (3 / 56 : ℝ) :=
      fun hG hr₀ hr₀R hc₀ hC hM hg =>
        outer_collar_holder_stability hG hr₀ hr₀R hc₀ hC hM hg
  -- Control 2: `outer_collar_holder_stability` cannot be closed with exponent `1`
  -- in place of `3/56`.
  fail_if_success
    have : ∀ (hG : SmoothMetric H) (hr₀ : (0 : ℝ) < 1 / 2) (hr₀R : (1 / 2 : ℝ) < 2)
        (hc₀ : (0 : ℝ) < 1) (hC : (0 : ℝ) < 2) (hM : (0 : ℝ) ≤ 2 / 25)
        (hg : CollarMetricBounds H (metricDeriv H) (1 / 2) 2 1 2 (2 / 25))
        (hconv : 3 / (2 * 1) * (2 / 25) * 2 < 1),
        ∃ (σ C_stab : ℝ), 0 < σ ∧ (1 / 2 : ℝ) < 2 - σ ∧ 0 < C_stab ∧
          ∀ {f : E3 → ℝ} {M_f L E : ℝ}, 0 ≤ M_f → 0 ≤ L → 0 ≤ E →
            ContinuousOn f (outerShell3D (1 / 2) 2) →
            (∀ z ∈ outerShell3D (1 / 2) 2, |f z| ≤ M_f) →
            (∀ z₁ ∈ outerShell3D (1 / 2) 2, ∀ z₂ ∈ outerShell3D (1 / 2) 2,
              |f z₁ - f z₂| ≤ L * ‖z₁ - z₂‖) →
            ShellXRayBound H (metricDeriv H) (1 / 2) 2 f E →
            ∀ z ∈ outerShell3D (2 - σ) 2,
              |f z| ≤ C_stab * (1 + M_f + L) * E ^ (1 : ℝ) :=
      fun hG hr₀ hr₀R hc₀ hC hM hg hconv =>
        outer_collar_holder_stability hG hr₀ hr₀R hc₀ hC hM hg hconv
  trivial

end MathlibExtTest.Analysis.Scattering.ThinCapShellHolderStability3D
