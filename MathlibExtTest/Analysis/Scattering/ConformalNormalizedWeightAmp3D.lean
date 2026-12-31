/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D

/-!
# Tests for `ConformalNormalizedWeightAmp3D`

Negative controls for the main theorem, a twin in which the un-normalized weight error is not `0`
but the normalized one is, with `LaunchBlockSmooth` proved, and the axiom audit.
-/

open MeasureTheory Set Metric
open MathlibExt.Analysis.Scattering.ConformalJacobiWeightPerturbation3D
open MathlibExt.Analysis.Scattering.ConformalWeightedVecCapForm3D
open MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Negative controls: the theorem needs `A4` and the launch smoothness -/

example {lam : ℝ} (hlam : 0 < lam) {DΦ : E6 → ℝ → E6 →L[ℝ] E6} {R : ℝ} {x₁ : E3}
    {ρ ρJ d S : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {χ : ℝ → ℝ} (hA4 : A4Statement)
    (hM : LaunchBlockSmooth DΦ R x₁ ρJ) (hρJ : 0 < ρJ) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hO : O x₁ = ρ • EuclideanSpace.single 2 1)
    (hχ : SlopeCut χ S) : ∀ A > 0, ∃ ρ₀ > 0, ∀ η : ℝ, 0 < η → lensCap x₁ d ρ η ⊆ ball x₁ ρ₀ →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ ρ₁ > 0, (∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2) →
        ∀ (w : E3 → E3) (m : ℝ), Measurable w → (∀ z, ‖w z‖ ≤ m) →
          (∀ z ∉ lensCap x₁ d ρ η, w z = 0) →
          |(h ^ 3)⁻¹ * (nVecCapForm DΦ R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w -
              nVecCapForm flatWeight R x₁ d ρ η (fun h => capWeight χ x₁ d h) h w)| ≤
            A * ∑ i, capHalfNorm lam O x₁ d ((1 + d) * ρ - η) h (fun z => w z i) := by
  fail_if_success
    (clear hA4
     exact normalized_error_le (by assumption) hlam hM hρJ hρ hx hd0 hd1 hO hχ)
  fail_if_success
    (clear hM
     exact normalized_error_le hA4 hlam (by assumption) hρJ hρ hx hd0 hd1 hO hχ)
  exact normalized_error_le hA4 hlam hM hρJ hρ hx hd0 hd1 hO hχ

/-! ## A twin: a constant weight `2 · flat`

Its diagonal value is `2`, not `1`, so the un-normalized error is `wVecCapForm flat` itself (not
small against the flat form). The normalization removes it exactly; `LaunchBlockSmooth` holds. -/

/-- The weight `2 · DΦ₂_flat`. -/
noncomputable def twoWeight : E6 → ℝ → E6 →L[ℝ] E6 := fun p τ => (2 : ℝ) • flatWeight p τ

theorem velBlock_two (R : ℝ) (y ω : E3) : velBlock twoWeight R y ω = (2 : ℝ) • 1 := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp [velBlock_apply, twoWeight, flatWeight_snd]

/-- `2 · 1` as a unit. -/
noncomputable def twoU : (E3 →L[ℝ] E3)ˣ :=
  ⟨(2 : ℝ) • 1, (2⁻¹ : ℝ) • 1, by ext; simp, by ext; simp⟩

example (R : ℝ) (x₁ : E3) (ρ : ℝ) : LaunchBlockSmooth twoWeight R x₁ ρ := by
  refine ⟨univ, isOpen_univ, subset_univ _, ?_, fun p _ => ?_⟩
  · simp only [velBlock_two]; exact contDiffOn_const
  · rw [velBlock_two]; exact twoU.isUnit

theorem wChord_two (R : ℝ) (w : E3 → E3) (z ω : E3) :
    wChord twoWeight R w z ω = (2 : ℝ) • wChord flatWeight R w z ω := by
  simp [wChord, twoWeight, integral_smul]

/-- The un-normalized form of `2 · flat` is twice the flat one: its error is the flat form. -/
example (R : ℝ) (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (w : E3 → E3) :
    wVecCapForm twoWeight R x₀ d r η W h w = 2 * wVecCapForm flatWeight R x₀ d r η W h w := by
  simp only [wVecCapForm, wChord_two, inner_smul_right, mul_left_comm (W _ _ _) (2 : ℝ),
    integral_const_mul, mul_left_comm (Real.exp _) (2 : ℝ)]

/-- The normalized forms agree exactly. -/
example (R : ℝ) (x₀ : E3) (d r η : ℝ) (W : ℝ → E3 → Dir → ℝ) (h : ℝ) (w : E3 → E3) :
    nVecCapForm twoWeight R x₀ d r η W h w = nVecCapForm flatWeight R x₀ d r η W h w := by
  have e : ∀ c : E3, Ring.inverse ((2 : ℝ) • (1 : E3 →L[ℝ] E3)) ((2 : ℝ) • c) = c := fun c => by
    rw [show (2 : ℝ) • (1 : E3 →L[ℝ] E3) = (twoU : E3 →L[ℝ] E3) from rfl, Ring.inverse_unit]
    simp [twoU, smul_smul]
  simp only [nVecCapForm, velBlock_two, velBlock_flat, wChord_two, e, Ring.inverse_one,
    one_apply_eq_self]

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.normalized_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalized_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.nAmp_ampBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nAmp_ampBounds

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.ampBounds_of_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampBounds_of_diag

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.integral_dir_eq_kernel_gen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_dir_eq_kernel_gen

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.nVecCapForm_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nVecCapForm_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.entry_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entry_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.abs_kernel_cap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_kernel_cap_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.nVecCapForm_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nVecCapForm_flat

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNormalizedWeightAmp3D.contDiffAt_exitTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_exitTime
