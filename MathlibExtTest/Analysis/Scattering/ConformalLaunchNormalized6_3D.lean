/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D

/-!
# Tests for `ConformalLaunchNormalized6_3D`

Negative controls for the 6×6 theorem (it needs `A4`, the launch smoothness and the exit sphere
outside the cap), the nonzero conformal factor of the instance, and the axiom audit.
-/

open MeasureTheory Set Metric
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D
open MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
open MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Negative controls -/

example {lam : ℝ} (hlam : 0 < lam) {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3}
    {ρ ρJ d S : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {χ : ℝ → ℝ} (hA4 : A4Statement)
    (hM : LaunchSmooth6 DΦ R x₁ ρJ) (hR : ‖x₁‖ + ρJ < R) (hρJ : 0 < ρJ) (hρ : 0 < ρ)
    (hx : ‖x₁‖ = ρ) (hd0 : 0 < d) (hd1 : d ≤ 1) (hO : O x₁ = ρ • EuclideanSpace.single 2 1)
    (hχ : SlopeCut χ S) : ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ ρ₁ > 0, (∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2) →
        ∀ (w : E3 → E3) (m : ℝ), Measurable w → (∀ z, ‖w z‖ ≤ m) →
          (∀ z ∉ lensCap x₁ d ρ η, w z = 0) →
          |(h ^ 3)⁻¹ * (nVecCapForm6 DΦ R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w -
              nVecCapForm6 flatWeight R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w)| ≤
            A * ∑ i, capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i) := by
  fail_if_success
    (clear hA4
     exact normalized6_error_le (by assumption) hlam hM hR hρJ hρ hx hd0 hd1 hO hχ)
  fail_if_success
    (clear hM
     exact normalized6_error_le hA4 hlam (by assumption) hR hρJ hρ hx hd0 hd1 hO hχ)
  fail_if_success
    (clear hR
     exact normalized6_error_le hA4 hlam hM (by assumption) hρJ hρ hx hd0 hd1 hO hχ)
  exact normalized6_error_le hA4 hlam hM hR hρJ hρ hx hd0 hd1 hO hχ

/-! ## The instance has a nonzero conformal factor -/

example : bumpF bumpC = 1 := bumpF_center

example : ∃ x ∈ MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D.outerShell3D (1 / 2) 1,
    bumpF x ≠ 0 :=
  bumpF_ne_zero_on_shell

example : bumpF ≠ 0 := bumpF_ne_zero

/-- The flat weight meets `LaunchSmooth6` when the exit sphere is outside the cap. -/
example : LaunchSmooth6 flatWeight 2 (0 : E3) 1 :=
  launchSmooth6_flat (by norm_num)

/-- On the diagonal the 6×6 amplitude is the identity, for any flow derivative invertible there. -/
example {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {z ω : E3} (hω : ω ≠ 0)
    (hu : IsUnit (launchD DΦ R z ω)) : nAmpMap6 DΦ R (z, z, ω) = ContinuousLinearMap.id ℝ E3 :=
  nAmpMap6_diag hω hu

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.normalized6_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalized6_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.chord_normalized6_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chord_normalized6_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.bump_normalized6_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_normalized6_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.ampForm_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampForm_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.ampEnt_ampBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampEnt_ampBounds

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.LaunchSmooth6.ampSmooth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LaunchSmooth6.ampSmooth

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.nVecCapForm6_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nVecCapForm6_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.nVecCapForm6_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nVecCapForm6_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.normalized6_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalized6_integrand

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.bump_collarMetricBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_collarMetricBounds

/--
info: 'MathlibExt.Analysis.Scattering.ConformalLaunchNormalized6_3D.launchSmooth6_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchSmooth6_flat
