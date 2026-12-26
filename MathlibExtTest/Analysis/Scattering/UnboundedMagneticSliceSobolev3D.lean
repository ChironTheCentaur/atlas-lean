/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSliceSobolev3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open scoped ENNReal

/-! Statement freeze for MS3b: the kernel integral and the headline, verbatim. -/

example (σ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    slobD σ f = ∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) := rfl

example {σ : ℝ} (hσ : 1 / 3 < σ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous f →
      ∀ (P : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)),
        ∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (3 : ℝ) ≤
          C * ((∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) + ∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ)) :=
  lintegral_plane_rpow_three_le hσ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_mul_rpow_three_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul_rpow_three_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.setLIntegral_rpow_three_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setLIntegral_rpow_three_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_ballAvg_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_ballAvg_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.tendsto_ballAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_ballAvg

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_ballAvg_sub_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_ballAvg_sub_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_ballAvg_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_ballAvg_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_stepFun_plane_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_stepFun_plane_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.ballInd_mul_le_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballInd_mul_le_kernel

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_le_tsum_dyPiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_le_tsum_dyPiece

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.tsum_rpow_three_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_rpow_three_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_baseFun_plane_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_baseFun_plane_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_rpow_le_tsum_dyG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_rpow_le_tsum_dyG

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_plane_le_abstract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_plane_le_abstract

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.dyW_weight_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dyW_weight_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.dyE_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dyE_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.dyK_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dyK_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.tsum_dyK_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_dyK_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_plane_rpow_three_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_plane_rpow_three_le
