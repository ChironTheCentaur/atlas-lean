/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D

set_option autoImplicit false

open Set Real InnerProductGeometry
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.HerglotzWaveguideBoundaryNonUniqueness3D
  MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStripping3D
  MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `HerglotzOuterShellLayerStrippingStability3D`: the shell stability bound for
D7's Gerver–Markushevich pair `wgN wgB₁`, `wgN wgB₂` (different slow cores, identical boundary
distances, so every `δ > 0` is admissible), the shell slope past the horizon, the waveguide slope
constant, and exact axiom checks. -/

/-- The Gerver–Markushevich pair: different cores inside `(1, e)`, identical boundary distances, so
the shell bound holds for every admissible `δ`. -/
example {δ r₁ r₂ : ℝ} (hδ : 0 < δ)
    (hsmall : 16 * δ < 3 * exp (-1) / 2 *
      min (rayAngle (wgN wgB₁) 3 ((1 + 3 * exp (-1)) / 2))
        (rayAngle (wgN wgB₂) 3 ((1 + 3 * exp (-1)) / 2)) ^ 2)
    (hr₁ : r₁ ∈ Ioo (exp 1) 3) (hr₂ : r₂ ∈ Ioo (exp 1) 3)
    (hs : rho (wgN wgB₁) r₁ = rho (wgN wgB₂) r₂)
    (hpr : (1 + 3 * exp (-1)) / 2 < rho (wgN wgB₁) r₁) :
    |Real.log (r₂ / r₁)| ≤ √(2 * (2 * √(3 * exp (-1) / 2 * δ)) / rho (wgN wgB₁) r₁) := by
  obtain ⟨-, -, -, -, -, hd, -⟩ := waveguide_3D_boundary_distance_nonuniqueness
  have hb₁1 : wgB₁ 1 = 0 := by simp [wgB₁]
  have hb₂1 : wgB₂ 1 = 0 := by simp [wgB₂, wgB₁]
  have hbc₂ : Continuous wgB₂ := wgB₁_continuous.comp (continuous_const.sub continuous_id)
  have hb₂_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ wgB₂ t := fun t ht =>
    wgB₁_nonneg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine wgN_outerShell_stability_example wgB₁_continuous hb₁1 wgB₁_nonneg hbc₂ hb₂1 hb₂_nn hδ
    hsmall (fun x hx y hy _ => ?_) hr₁ hr₂ hs hpr
  rw [hd x (by simpa using hx) y (by simpa using hy), sub_self, abs_zero]
  exact hδ.le

/-- Past the horizon angle the shell slope is the floor `p₀`. -/
example (pinv : ℝ → ℝ) : shellSlope pinv 1 (1 / 2) 2 = 1 / 2 := by
  simp [shellSlope]

/-- Below the horizon angle it is the inverse angle map. -/
example (pinv : ℝ → ℝ) : shellSlope pinv 1 (1 / 2) (1 / 3) = pinv (1 / 3) := by
  simp only [shellSlope]; norm_num

/-- The waveguide slope constant for the empty core. -/
example : ∀ q ∈ Ioo (1 : ℝ) (3 * exp (-1)), ∀ q' ∈ Ioo (1 : ℝ) (3 * exp (-1)),
    |q - q'| ≤ 3 * exp (-1) / 2 *
      |rayAngle (wgN (fun _ => 0)) 3 q - rayAngle (wgN (fun _ => 0)) 3 q'| :=
  wgN_angle_lipschitz _

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.landau_one_side_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms landau_one_side_on

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.abs_slope_sub_le_landau_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_slope_sub_le_landau_on

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.clampP_antitoneOn_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms clampP_antitoneOn_above

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.integrableOn_arcosh_clampP_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms integrableOn_arcosh_clampP_above

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.pi_mul_log_eq_integral_arcosh_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms pi_mul_log_eq_integral_arcosh_above

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.abs_log_le_of_clampP_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_log_le_of_clampP_close

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.isAngleSlopeAbove_shellSlope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms isAngleSlopeAbove_shellSlope

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.clampP_shellSlope_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms clampP_shellSlope_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.abs_log_le_of_radialBdryDist_outerShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_log_le_of_radialBdryDist_outerShell

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.abs_index_sub_le_of_radialBdryDist_outerShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms abs_index_sub_le_of_radialBdryDist_outerShell

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.realizes_of_dominant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms realizes_of_dominant

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.exists_dominant_collar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms exists_dominant_collar

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.exists_collar_stability_outerShell_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms exists_collar_stability_outerShell_3D

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.wgN_angle_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms wgN_angle_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.HerglotzOuterShellLayerStrippingStability3D.wgN_outerShell_stability_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms wgN_outerShell_stability_example
