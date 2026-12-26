/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D`

Axiom audits, the frozen radial potential, the frozen weak-gradient identity and the frozen
headline (with `CurlEqDistr` unfolded), so that rungs M5b and M5c see any drift.
-/

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.fderiv_apply_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.pd_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_coord

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.pd_coord_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_coord_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.pd_scale'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_scale'

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.radPot_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radPot_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.norm_radPot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_radPot_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.stronglyMeasurable_radPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_radPot

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.curl_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_step

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.integral_rescale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_rescale

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.hasDerivAt_scaledTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_scaledTest

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.integral_hK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_hK

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.integral_ray_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ray_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.integral_radPot_mul_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_radPot_mul_pd

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.integrable_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPoincare3D.exists_gradient_of_curlEqDistr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gradient_of_curlEqDistr

/-- Frozen: the radial potential. -/
example (W : Fin 3 → R3 → ℂ) (x : R3) :
    radPot W x = -∫ t in Ioi (1 : ℝ), ∑ j, W j (t • x) * ((x j : ℝ) : ℂ) := rfl

/-- Frozen: the weak-gradient identity for the radial potential. -/
example {R : ℝ} (hR : 0 ≤ R) {W : Fin 3 → R3 → ℂ} (hm : ∀ j, StronglyMeasurable (W j))
    (hWi : ∀ j, Integrable (W j) volume)
    (hs : ∀ j x, x ∉ closedBall (0 : R3) R → W j x = 0)
    (hc : ∀ φ, IsTest φ → ∀ j k, ∫ x, W k x * pd j φ x = ∫ x, W j x * pd k φ x)
    {φ : R3 → ℂ} (hφ : IsTest φ) (k : Fin 3) :
    ∫ x, radPot W x * fderiv ℝ φ x (EuclideanSpace.single k 1) = -∫ x, W k x * φ x :=
  integral_radPot_mul_pd hR hm hWi hs hc hφ k

/-- Frozen headline: the Poincaré lemma, `CurlEqDistr` unfolded. -/
example {R a : ℝ} (hR : 0 ≤ R) {A₁ A₂ : Fin 3 → R3 → ℂ}
    (hm₁ : ∀ j, StronglyMeasurable (A₁ j)) (hm₂ : ∀ j, StronglyMeasurable (A₂ j))
    (hb₁ : ∀ j x, ‖A₁ j x‖ ≤ a) (hb₂ : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hs₁ : ∀ j x, x ∉ closedBall (0 : R3) R → A₁ j x = 0)
    (hs₂ : ∀ j x, x ∉ closedBall (0 : R3) R → A₂ j x = 0)
    (hcurl : ∀ φ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ → ∀ j k : Fin 3,
      ∫ x, (A₁ k x - A₂ k x) * fderiv ℝ φ x (EuclideanSpace.single j 1) =
        ∫ x, (A₁ j x - A₂ j x) * fderiv ℝ φ x (EuclideanSpace.single k 1)) :
    ∃ ψ : R3 → ℂ, StronglyMeasurable ψ ∧ (∀ x, ‖ψ x‖ ≤ 3 * (2 * a) * R) ∧
      (∀ x, R < ‖x‖ → ψ x = 0) ∧
      ∀ φ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ → ∀ k : Fin 3,
        ∫ x, ψ x * fderiv ℝ φ x (EuclideanSpace.single k 1) =
          -∫ x, (A₁ k x - A₂ k x) * φ x :=
  exists_gradient_of_curlEqDistr hR hm₁ hm₂ hb₁ hb₂ hs₁ hs₂ hcurl
