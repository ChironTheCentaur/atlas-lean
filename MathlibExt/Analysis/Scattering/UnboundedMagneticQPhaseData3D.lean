/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D

/-!
# `L²` sizes of the phase data `ψ · (κ_N ∗ f)` and of their derivatives

Row q3 of Haberman's Theorem A. The phase data of the q step are `G j = ψ · P_{≤N} H̃ⱼ`, i.e.
`trm ψ κ N (H̃ j)` with `κ` the low-pass kernel (`UnboundedMagneticPhaseDeriv3D.trm`). The frame
average `UnboundedMagneticQPhaseAvgL23D.lintegral_pd_frameSum_le_L2` needs `‖G j‖₂` and
`‖∂ᵢ G j‖₂`; here (Young in `L²`, `‖κ_N‖₁ = ‖κ‖₁`, `∂ᵢ (κ_N ∗ f) = N (∂ᵢκ)_N ∗ f`):

* `eLpNorm_trm_two_le`: `‖ψ (κ_N ∗ f)‖₂ ≤ Bψ ‖κ‖₁ ‖f‖₂`;
* `eLpNorm_pd_trm_two_le`: `‖∂ᵢ(ψ (κ_N ∗ f))‖₂ ≤ B'ψ ‖κ‖₁ ‖f‖₂ + N Bψ ‖∂ᵢκ‖₁ ‖f‖₂`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseData3D

open MeasureTheory Filter Metric Set
open scoped ENNReal SchwartzMap LineDeriv
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D

theorem integrable_dil (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) : Integrable (dil N κ) :=
  ((κ.integrable).comp_smul hN.ne').smul (N ^ 3)

/-- **Young in `L²` for the dilated kernel**: `‖κ_N ∗ f‖₂ ≤ ‖κ‖₁ ‖f‖₂`. -/
theorem eLpNorm_convK_dil_two_le (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (convK (dil N κ) f) 2 volume ≤
      ENNReal.ofReal (∫ z, ‖κ z‖) * eLpNorm f 2 volume := by
  have h := eLpNorm_conv_le_young_two (integrable_dil κ hN) hf
  rw [lintegral_enorm_dil κ hN] at h
  exact h

/-- `‖ψ (κ_N ∗ f)‖₂ ≤ Bψ ‖κ‖₁ ‖f‖₂`. -/
theorem eLpNorm_trm_two_le {ψ : R3 → ℂ} (hψc : Continuous ψ) {Bψ : ℝ} (hψ : ∀ x, ‖ψ x‖ ≤ Bψ)
    (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ} (hf : Integrable f) :
    eLpNorm (trm ψ κ N f) 2 volume ≤
      ENNReal.ofReal Bψ * (ENNReal.ofReal (∫ z, ‖κ z‖) * eLpNorm f 2 volume) := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := convK (dil N κ) f)
    (hψc.mul (continuous_convK_dil κ hN hf)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_) 2).trans
    (by gcongr; exact eLpNorm_convK_dil_two_le κ hN hf.aestronglyMeasurable)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hψ x) (norm_nonneg _)

/-- The derivative of `ψ (κ_N ∗ f)`, unscaled. -/
theorem pd_trm_eq {ψ : R3 → ℂ} (hψ : Differentiable ℝ ψ) (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N)
    {f : R3 → ℂ} (hf : Integrable f) (i : Fin 3) (a : R3) :
    pd i (trm ψ κ N f) a = trm (pd i ψ) κ N f a + (N : ℂ) * trm ψ (∂_{ev i} κ) N f a := by
  have h := pd_trm hψ κ hN hf i a
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : trm (fun a => (N : ℂ)⁻¹ * pd i ψ a) κ N f a = (N : ℂ)⁻¹ * trm (pd i ψ) κ N f a := by
    simp only [trm]; ring
  rw [e] at h
  have h2 := congrArg (fun z => (N : ℂ) * z) h
  simp only [← mul_assoc, mul_inv_cancel₀ hN', one_mul, mul_add] at h2
  exact h2

/-- **`‖∂ᵢ(ψ (κ_N ∗ f))‖₂ ≤ B'ψ ‖κ‖₁ ‖f‖₂ + N Bψ ‖∂ᵢκ‖₁ ‖f‖₂`.** -/
theorem eLpNorm_pd_trm_two_le {i : Fin 3} {ψ : R3 → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {Bψ Bd : ℝ}
    (hψb : ∀ x, ‖ψ x‖ ≤ Bψ) (hdb : ∀ x, ‖pd i ψ x‖ ≤ Bd) (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N)
    {f : R3 → ℂ} (hf : Integrable f) :
    eLpNorm (pd i (trm ψ κ N f)) 2 volume ≤
      ENNReal.ofReal Bd * (ENNReal.ofReal (∫ z, ‖κ z‖) * eLpNorm f 2 volume) +
        ENNReal.ofReal N * (ENNReal.ofReal Bψ *
          (ENNReal.ofReal (∫ z, ‖(∂_{ev i} κ : 𝓢(R3, ℂ)) z‖) * eLpNorm f 2 volume)) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have e : pd i (trm ψ κ N f) =
      fun a => trm (pd i ψ) κ N f a + (N : ℂ) • trm ψ (∂_{ev i} κ) N f a := by
    funext a; rw [pd_trm_eq hd κ hN hf i a, smul_eq_mul]
  have hc1 : Continuous (trm (pd i ψ) κ N f) :=
    (UnboundedMagneticQPhaseAvg3D.continuous_pd hψ i).mul (continuous_convK_dil κ hN hf)
  have hc2 : Continuous (trm ψ (∂_{ev i} κ) N f) :=
    hψ.continuous.mul (continuous_convK_dil _ hN hf)
  rw [e, show (fun a => trm (pd i ψ) κ N f a + (N : ℂ) • trm ψ (∂_{ev i} κ) N f a) =
      trm (pd i ψ) κ N f + (N : ℂ) • trm ψ (∂_{ev i} κ) N f from rfl]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  gcongr
  · exact eLpNorm_trm_two_le (UnboundedMagneticQPhaseAvg3D.continuous_pd hψ i) hdb κ hN hf
  · rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN.le]
    gcongr
    exact eLpNorm_trm_two_le hψ.continuous hψb _ hN hf

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseData3D
