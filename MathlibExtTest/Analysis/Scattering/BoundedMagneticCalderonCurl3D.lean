/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D`

Axiom audits, the frozen Fourier-to-curl step (with `Ŵ` unfolded) and the frozen headline
(with `CurlEqDistr` unfolded), so that rungs M5 and M6 see any drift.
-/

open MeasureTheory Metric Filter Topology
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.sum_cr_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_cr_sq

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.sum_mul_cr_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mul_cr_left

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.sum_mul_cr_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mul_cr_right

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.rpow_neg_half_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_neg_half_sq

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.isCRZeta_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCRZeta_frame

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.frame_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frame_add

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.continuous_expPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_expPhase

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.integrable_mul_expPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_expPhase

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.integral_sum_mul_expPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sum_mul_expPhase

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.sum_mul_fW_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mul_fW_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.fW_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fW_cross

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.gj_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gj_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.fourier_eq_fW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_fW

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.integral_mul_fourier_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_fourier_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.curlEqDistr_of_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlEqDistr_of_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonCurl3D.curlEqDistr_of_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curlEqDistr_of_data

/-- Frozen: the frame `ζ± = γ₁ ± iγ₂` is admissible and orthogonal to `ξ`. -/
example {ξ v : Fin 3 → ℝ} (hξ : 0 < ∑ j, ξ j ^ 2) (hv : 0 < ∑ j, v j ^ 2)
    (hξv : ∑ j, ξ j * v j = 0) :
    IsCRZeta (frame ξ v (-1)) 1 ∧ ∑ j, ξ j * (frame ξ v (-1) j).re = 0 ∧
      ∑ j, ξ j * (frame ξ v (-1) j).im = 0 :=
  isCRZeta_frame hξ hv hξv (by norm_num)

/-- Frozen: Fourier transform parallel to `ξ` ⇒ equal distributional cross derivatives. -/
example {W : Fin 3 → R3 → ℂ} (hW : ∀ j, Integrable (W j) volume)
    (hcross : ∀ (η : R3) (j k : Fin 3),
      (η j : ℂ) * ∫ x, W k x * Complex.exp (Complex.I * ∑ i, (η i : ℂ) * (x i : ℂ)) =
        (η k : ℂ) * ∫ x, W j x * Complex.exp (Complex.I * ∑ i, (η i : ℂ) * (x i : ℂ)))
    {φ : R3 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) (j k : Fin 3) :
    ∫ x, W k x * fderiv ℝ φ x (EuclideanSpace.single j 1) =
      ∫ x, W j x * fderiv ℝ φ x (EuclideanSpace.single k 1) :=
  curlEqDistr_of_fourier hW hcross hφ j k

/-- Frozen headline: equal curls, `CurlEqDistr` unfolded. -/
example {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hA₁a : ∀ j x, ‖A₁ j x‖ ≤ a) (hA₂a : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    ∀ φ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ → ∀ j k : Fin 3,
      ∫ x, (A₁ k x - A₂ k x) * fderiv ℝ φ x (EuclideanSpace.single j 1) =
        ∫ x, (A₁ j x - A₂ j x) * fderiv ℝ φ x (EuclideanSpace.single k 1) :=
  curlEqDistr_of_data hR hRR' ha hQ hA₁ hA₂ hq₁ hq₂ hA₁a hA₂a hq₁a hq₂a hdata
