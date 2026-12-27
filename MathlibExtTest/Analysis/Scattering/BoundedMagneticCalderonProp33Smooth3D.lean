/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D`

Axiom audits, the frozen smooth Prop. 3.3 and the frozen headline Fourier statement, so that
rung M4d sees any drift.
-/

open MeasureTheory Metric Filter Topology
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.CaroRogersProp24R3Contract
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.norm_planeMap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeMap_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.norm_cauchyPhase_le_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cauchyPhase_le_decay

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.integral_norm_cauchyPhase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_cauchyPhase_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.integral_inv_norm_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inv_norm_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.exists_pd_cutR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_pd_cutR_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.isUnitCR_of_isCRZeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnitCR_of_isCRZeta

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.sum_zeta_mul_xi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_zeta_mul_xi

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.norm_exp_sub_one_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_sub_one_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.integral_mul_exp_cauchyPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_exp_cauchyPhase

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.cauchyPhase_neg_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchyPhase_neg_dir

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.cauchyPhase_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchyPhase_sub

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.kuPhase_add_kuPhase_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kuPhase_add_kuPhase_neg

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.integrable_of_isBddMagPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_isBddMagPot

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.integral_norm_moll_defect_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_moll_defect_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.norm_integral_moll_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_moll_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D.integral_zeta_W_exp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_zeta_W_exp_eq_zero

/-- Frozen: the smooth Prop. 3.3. -/
example {ζ0 : Fin 3 → ℂ} (hζ : IsCRZeta ζ0 1) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) {g : R3 → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    ∫ x, g x * Complex.exp ((2 * Real.pi)⁻¹ *
        ∫ w : ℂ, (-Complex.I * g (x - planeMap ζ0 w)) / w) *
        Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) =
      ∫ x, g x * Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) :=
  integral_mul_exp_cauchyPhase hζ hr hi hg hgc

/-- Frozen headline: the Fourier conclusion. -/
example {R R' a Q₀ : ℝ} (hR : 0 < R) (hRR' : R < R') (ha : 0 ≤ a)
    (hQ : 0 ≤ Q₀) {A₁ A₂ : Fin 3 → R3 → ℂ} {q₁ q₂ : R3 → ℂ}
    (hA₁ : ∀ j, IsBddMagPot R (A₁ j)) (hA₂ : ∀ j, IsBddMagPot R (A₂ j))
    (hq₁ : IsBddMagPot R q₁) (hq₂ : IsBddMagPot R q₂)
    (hA₁a : ∀ j x, ‖A₁ j x‖ ≤ a) (hA₂a : ∀ j x, ‖A₂ j x‖ ≤ a)
    (hq₁a : ∀ x, ‖q₁ x‖ ≤ Q₀) (hq₂a : ∀ x, ‖q₂ x‖ ≤ Q₀)
    (hdata : ExteriorMagDataSubset R R' A₁ q₁ A₂ q₂)
    {ζ0 : Fin 3 → ℂ} (hζ0 : IsCRZeta ζ0 1) {ξ : R3}
    (hr : ∑ j, ξ j * (ζ0 j).re = 0) (hi : ∑ j, ξ j * (ζ0 j).im = 0) :
    ∫ x, (∑ j, ζ0 j * (A₁ j x - A₂ j x)) *
      Complex.exp (Complex.I * ∑ j, (ξ j : ℂ) * (x j : ℂ)) = 0 :=
  integral_zeta_W_exp_eq_zero hR hRR' ha hQ hA₁ hA₂ hq₁ hq₂ hA₁a hA₂a hq₁a hq₂a hdata hζ0 hr hi
