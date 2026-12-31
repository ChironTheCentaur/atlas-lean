/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChordTransversalExit3D
import MathlibExt.Analysis.Scattering.FlatCapLineForm3D

/-!
# Tests for `ChordTransversalExit3D`

* A non-flat instance: the metric `G = (1 + x₀² / 50) |dx|²` of #1624's test of
  `ThinCapShellInjectivity3D` (copied here, since that branch is not below this one). At
  `p = (3/2) e₂`, with `r₀ = 1`, `R' = 2`, `δ = 1/4`, `d = 1`, the launch `(p, e₀)` gets its
  transversal unit chord, and `exists_derivLipschitz_of_contDiff` gives the Lipschitz input.
* A negative control: without the slope hypothesis the cone step fails. For the Euclidean metric the
  radial launch `(p, -e₂)` is not in the cone, so `inCapCone_of_slope` with `hslope` dropped is
  false.
* Axiom audits.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.ChordTransversalExit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExtTest.Analysis.Scattering.ChordTransversalExit3D

set_option maxSynthPendingDepth 3

/-! ### The metric `G` (from #1624's test) -/

/-- The first coordinate. -/
noncomputable abbrev px : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- The Euclidean form. -/
noncomputable abbrev B₀ : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ

/-- The metric `(1 + x₀² / 50) |dx|²`. -/
noncomputable def G (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ := (1 + x 0 ^ 2 / 50) • B₀

theorem G_apply (x a b : E3) : G x a b = (1 + x 0 ^ 2 / 50) * inner ℝ a b := rfl

theorem hasFDerivAt_G (x : E3) :
    HasFDerivAt G (((x 0 / 25) • px).smulRight B₀) x := by
  have h1 : HasFDerivAt (fun x : E3 => 1 + x 0 ^ 2 / 50) ((x 0 / 25) • px) x := by
    have h := (((px.hasFDerivAt (x := x)).pow 2).mul_const (1 / 50 : ℝ)).const_add 1
    convert h using 1
    · ext y; simp [div_eq_mul_inv]
    · ext y; simp; ring
  exact h1.smul_const B₀

theorem metricDeriv_G (x a b u : E3) :
    metricDeriv G x a b u = x 0 / 25 * (u 0 * inner ℝ a b) := by
  rw [metricDeriv_apply, (hasFDerivAt_G x).fderiv]
  exact mul_assoc (x 0 / 25) (u 0) (inner ℝ a b)

theorem contDiff_G : ContDiff ℝ 3 G := by
  have h : ContDiff ℝ 3 fun x : E3 => 1 + x 0 ^ 2 / 50 :=
    contDiff_const.add ((px.contDiff.pow 2).div_const _)
  exact h.smul contDiff_const

theorem abs_px_le (x : E3) : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0

theorem bounds_G (r₀ : ℝ) : CollarMetricBounds G (metricDeriv G) r₀ 2 1 2 (2 / 25) where
  symm x _ u w := by rw [G_apply, G_apply, real_inner_comm]
  cont := contDiff_G.continuous.continuousOn
  deriv x _ a b := (hasFDerivAt_metric_apply
    (hasFDerivAt_G x).differentiableAt a b).hasFDerivWithinAt
  lower x _ w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg (sq_nonneg (x 0)) (sq_nonneg ‖w‖)]
  upper x hx w := by
    rw [G_apply, real_inner_self_eq_norm_sq]
    have h1 : x 0 ^ 2 ≤ 2 ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_px_le x).trans hx.2) 2
    nlinarith [sq_nonneg ‖w‖]
  deriv_bd x hx u v w := by
    rw [metricDeriv_G, abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
    have h1 := (abs_px_le x).trans hx.2
    have h2 := abs_px_le w
    have h3 := abs_real_inner_le_norm u v
    calc _ ≤ 2 / 25 * (‖w‖ * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring

/-- `G` is not flat to first order: its derivative at `e₀` is not zero. -/
theorem metricDeriv_G_ne : metricDeriv G (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) ≠ 0 := by
  rw [metricDeriv_G]; simp

/-! ### The instance -/

/-- The base point `p = (3/2) e₂`. -/
noncomputable abbrev p₀ : E3 := (3 / 2 : ℝ) • EuclideanSpace.single 2 1

theorem norm_p₀ : ‖p₀‖ = 3 / 2 := by
  rw [norm_smul]; simp

theorem p₀_zero : p₀ 0 = 0 := by simp

/-- The `DerivLipschitz` input for `G` from `exists_derivLipschitz_of_contDiff`. -/
theorem derivLipschitz_G : ∃ K : ℝ, 0 ≤ K ∧ DerivLipschitz (metricDeriv G) 2 K :=
  exists_derivLipschitz_of_contDiff (contDiff_G.of_le (by norm_num)) two_pos (bounds_G 1)

theorem hconv_G : 3 / (2 * (1 : ℝ)) * (2 / 25) * 2 < 1 := by norm_num

/-- **Non-vacuity on a non-flat metric.** The tangent launch `(p₀, e₀)` of `G` gets a transversal
unit chord of the shell `1 ≤ ‖x‖ ≤ 2` with exits on `S₂`, staying in `‖x‖ ≥ 5/4`. -/
theorem chord_G :
    ∃ (γ γ' γ'' : ℝ → E3) (T t₀ : ℝ), IsUnitShellGeodesic3D G (metricDeriv G) γ γ' γ'' 1 2 T ∧
      ‖γ (-T)‖ = 2 ∧ ‖γ T‖ = 2 ∧ t₀ ∈ Ioo (-T) T ∧ γ t₀ = p₀ ∧
      γ' t₀ = EuclideanSpace.single 0 1 ∧
      (∀ t ∈ Icc (-T) T, 3 / 2 - 1 / 4 ≤ ‖γ t‖) ∧ (∀ t ∈ Ioo (-T) T, ‖γ t‖ < 2) ∧
      inner ℝ (γ (-T)) (γ' (-T)) < 0 ∧ 0 < inner ℝ (γ T) (γ' T) := by
  obtain ⟨K, hK0, hK⟩ := derivLipschitz_G
  refine exists_transversal_unit_chord (d := 1) one_pos two_pos (by norm_num) hK0 hconv_G
    (bounds_G 1) hK norm_p₀ (by norm_num) zero_le_one (by norm_num) zero_le_one (by norm_num)
    (mem_ball_self (radius₀_pos one_pos two_pos hconv_G (by norm_num) zero_le_one
      (by norm_num))) ?_ ?_
  · rw [G_apply, p₀_zero, real_inner_self_eq_norm_sq]; simp
  · have h : inner ℝ (p₀ + (1 : ℝ) • p₀) (EuclideanSpace.single 0 1 : E3) = 0 := by
      simp [EuclideanSpace.inner_single_right]
    rw [h, zero_pow two_ne_zero]
    positivity

/-! ### Negative control -/

/-- **The slope hypothesis is needed.** For the Euclidean metric, without `hslope` the cone step
`inCapCone_of_slope` is false: the radial launch `(p₀, -e₂)` is a unit launch at `p₀` but not in
the cone, since `⟪p₀, -e₂⟫² = 9/4` exceeds `κ (‖p₀‖² - (5/4)²) = 11/16` (`κ = 1`). -/
theorem slope_needed (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ ∀ z v : E3, z ∈ ball p₀ ρ → euclidG z v v = 1 →
      InCapCone p₀ 0 (3 / 2) (1 / 4) (convexConst 1 1 0 ((1 + 0) * 2)) z v := by
  intro h
  have h1 := h p₀ (-EuclideanSpace.single 2 1) (mem_ball_self hρ) (by
    change inner ℝ (-EuclideanSpace.single 2 1 : E3) (-EuclideanSpace.single 2 1) = (1 : ℝ)
    rw [real_inner_self_eq_norm_sq, norm_neg]; simp)
  simp only [InCapCone, capDepth, convexConst, zero_smul, add_zero, norm_p₀] at h1
  have h2 : inner ℝ p₀ (-EuclideanSpace.single 2 1 : E3) = -(3 / 2) := by
    simp [EuclideanSpace.inner_single_right]
  rw [h2] at h1
  norm_num at h1

/-! ### Axiom audits -/

/--
info: 'MathlibExt.Analysis.Scattering.ChordTransversalExit3D.exists_transversal_unit_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transversal_unit_chord

/--
info: 'MathlibExt.Analysis.Scattering.ChordTransversalExit3D.exists_transversal_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transversal_chord

/--
info: 'MathlibExt.Analysis.Scattering.ChordTransversalExit3D.inCapCone_of_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inCapCone_of_slope

/--
info: 'MathlibExt.Analysis.Scattering.ChordTransversalExit3D.exists_derivLipschitz_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_derivLipschitz_of_contDiff

/--
info: '_private.MathlibExtTest.Analysis.Scattering.ChordTransversalExit3D.0.MathlibExtTest.Analysis.Scattering.ChordTransversalExit3D.chord_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_G

end MathlibExtTest.Analysis.Scattering.ChordTransversalExit3D
