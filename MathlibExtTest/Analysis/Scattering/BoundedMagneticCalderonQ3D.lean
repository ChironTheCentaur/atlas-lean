/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D`

Axiom audits, the frozen Fourier injectivity, the frozen Fourier vanishing of `q₂ - q₁`, and the
frozen combined headline, so that rung M6 sees any drift.
-/

open MeasureTheory Metric Set
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.q_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms q_estimate

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.kuPhase_add_kuPhase_neg_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuPhase_add_kuPhase_neg_self

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.ae_eq_zero_of_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.exists_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_frame

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.tendsto_cgo_q_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgo_q_integral

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.integral_q_exp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_q_exp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.q_ae_eq_of_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms q_ae_eq_of_data

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonQ3D.curl_and_q_of_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl_and_q_of_data

/-- Frozen: Fourier injectivity on `L¹`. -/
example {f : R3 → ℂ} (hf : Integrable f volume)
    (h : ∀ ξ : R3, ∫ x, f x * Complex.exp (Complex.I * ∑ i, (ξ i : ℂ) * (x i : ℂ)) = 0) :
    ∀ᵐ x, f x = 0 :=
  ae_eq_zero_of_fourier hf h

/-- Frozen: the Fourier coefficients of `q₂ - q₁` vanish for a common potential. -/
example {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA : ∀ j, IsBddMagPot R (A j)) (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hAa : ∀ j x, ‖A j x‖ ≤ a) (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A q₁ A q₂) (ξ : R3) :
    ∫ x, (q₂ x - q₁ x) * Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) = 0 :=
  integral_q_exp_eq_zero hR hRR' ha hQ hA hq₁ hq₂ hAa hq₁a hq₂a hdata ξ

/-- Frozen headline: equal curls and `q₁ = q₂` a.e. under everywhere representatives. -/
example {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hm₁ : ∀ j, StronglyMeasurable (A₁ j)) (hm₂ : ∀ j, StronglyMeasurable (A₂ j))
    (hA₁a : ∀ j x, ‖A₁ j x‖ ≤ a) (hA₂a : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hs₁ : ∀ j x, x ∉ closedBall (0 : R3) R → A₁ j x = 0)
    (hs₂ : ∀ j x, x ∉ closedBall (0 : R3) R → A₂ j x = 0)
    (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂) :
    CurlEqDistr A₁ A₂ ∧ ∀ᵐ x, q₁ x = q₂ x :=
  curl_and_q_of_data hR hRR' ha hQ hA₁ hA₂ hq₁ hq₂ hm₁ hm₂ hA₁a hA₂a hs₁ hs₂ hq₁a hq₂a hdata
