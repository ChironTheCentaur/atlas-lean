/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FaddeevCGOBall3D

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
open MathlibExt.Analysis.Scattering.FaddeevResolventLp3D
open MathlibExt.Analysis.Scattering.FaddeevCGOBall3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.cos_image_Ioo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.cos_image_Ioo

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.integral_Ioo_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.integral_Ioo_cos

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.integral_two_pi_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.integral_two_pi_cos

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.continuous_avgC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.continuous_avgC

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.avgIntegrand_eq_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.avgIntegrand_eq_re

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.faddeevAvg_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.faddeevAvg_eq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_faddeevAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_faddeevAvg

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ae_coord_one_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ae_coord_one_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_faddeevKernel3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_faddeevKernel3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_lintegral_faddeevKernel3D_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_lintegral_faddeevKernel3D_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.lintegral_mul_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.lintegral_mul_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_lconv_le_of_measurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_lconv_le_of_measurable

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_lconv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_lconv_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_lconv_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_lconv_le'

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ballProj_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ballProj_ae

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_ballProj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_ballProj_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ballProj_eq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ballProj_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.enorm_conv_le_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.enorm_conv_le_ball

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_cgoBallOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_cgoBallOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.exists_tau_norm_cgoBallOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.exists_tau_norm_cgoBallOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.cgoBallOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.cgoBallOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ballProj_mulPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.ballProj_mulPot

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.mulPot_eq_of_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.mulPot_eq_of_cgo

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.exists_tau_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.exists_tau_cgo

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_indicator_resolvent_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.eLpNorm_indicator_resolvent_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.potBall_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.potBall_ae

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.exists_tau_cgo_psi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.exists_tau_cgo_psi

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_eLpNorm_indicator_cgo_psi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaddeevCGOBall3D.tendsto_eLpNorm_indicator_cgo_psi

/-! Statement pins: the headline statements, restated verbatim. -/

example (ρ : ℝ) :
    Tendsto (fun τ => ∫⁻ x in Metric.closedBall (0 : R3) ρ, ‖faddeevKernel3D τ x‖ₑ) atTop
      (𝓝 0) :=
  tendsto_lintegral_faddeevKernel3D_closedBall ρ

example {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℝ≥0∞} (hk : AEMeasurable k volume)
    {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) p volume ≤ (∫⁻ t, k t) * eLpNorm f p volume :=
  eLpNorm_lconv_le' hp1 hp hk hf

example (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₀ ≤ τ → ‖cgoBallOp hτ q R‖ ≤ 1 / 2 :=
  exists_tau_norm_cgoBallOp_le q hqB

example (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₀ ≤ τ → ∀ f : L6,
      (∃! u : L6, u = f + faddeevResolventOp hτ (mulPot q u)) ∧
      ∀ u : L6, u = f + faddeevResolventOp hτ (mulPot q u) →
        ‖u‖ ≤ (1 + 64 * (gnsConst : ℝ) ^ 2 * ‖q‖) * ‖f‖ :=
  exists_tau_cgo q hqB

example (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₀ ≤ τ →
      (∃! ψ : L6, ψ = faddeevResolventOp hτ (potBall q R + mulPot q ψ)) ∧
      ∀ ψ : L6, ψ = faddeevResolventOp hτ (potBall q R + mulPot q ψ) →
        ‖ψ‖ ≤ 64 * (gnsConst : ℝ) ^ 2 * ‖potBall q R‖ ∧
        eLpNorm ((Metric.closedBall (0 : R3) R).indicator ψ) (6 / 5) volume ≤
          2 * (∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ) *
            eLpNorm (potBall q R) (6 / 5) volume :=
  exists_tau_cgo_psi q hqB

example (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    (potBall q R : R3 → ℂ) =ᵐ[volume] q :=
  potBall_ae hqB

example (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) (ψ : ℝ → L6)
    (τ₁ : ℝ) (hψ : ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₁ ≤ τ →
      ψ τ = faddeevResolventOp hτ (potBall q R + mulPot q (ψ τ))) :
    Tendsto (fun τ => eLpNorm ((Metric.closedBall (0 : R3) R).indicator (ψ τ)) (6 / 5) volume)
      atTop (𝓝 0) :=
  tendsto_eLpNorm_indicator_cgo_psi q hqB ψ τ₁ hψ
