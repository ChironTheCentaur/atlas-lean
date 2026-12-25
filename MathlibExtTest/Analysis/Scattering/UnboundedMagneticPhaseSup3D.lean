/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseSup3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open scoped ENNReal

/-! Statement freeze for MS3c-1/2. -/

example (K f : EuclideanSpace ℝ (Fin 3) → ℂ) (a : EuclideanSpace ℝ (Fin 3)) :
    convK K f a = ∫ z, K z * f (a - z) := rfl

example {σ : ℝ} (hσ : 1 / 3 < σ) (ρ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : EuclideanSpace ℝ (Fin 3) → ℂ, Continuous g →
      (∀ z, ρ < ‖z‖ → g z = 0) →
      ∀ (P : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)),
        ‖∫ w : ℂ, w⁻¹ * g (x - P w)‖ₑ ≤
          C * ((∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) + slobD σ g) ^ (1 / (3 : ℝ)) :=
  enorm_cauchy_plane_le hσ ρ

example {K f : EuclideanSpace ℝ (Fin 3) → ℂ} (hK : Measurable K) (hf : Measurable f) (σ : ℝ)
    (hint : ∀ a, Integrable (fun z => K z * f (a - z))) :
    slobD σ (convK K f) ≤ (∫⁻ z, ‖K z‖ₑ) ^ (3 : ℝ) * slobD σ f :=
  slobD_convK_le hK hf σ hint

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_cauchy_plane_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_cauchy_plane_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_rpow_comp_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_rpow_comp_isometry

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.slobD_comp_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobD_comp_isometry

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_mul_rpow_three_le_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul_rpow_three_le_weighted

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.enorm_convK_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_convK_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.lintegral_convK_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_convK_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.slobD_convK_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobD_convK_le
