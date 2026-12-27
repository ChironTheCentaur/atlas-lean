/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaD4Frame3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaA3Term3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaProd3D

/-!
# Lemma lpchia in one frame (rung A2-3d-5a)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Lemma lpchia (arXiv 1512.01580), not the theorem.

For `φ = χ u` with `∂̄_e u = -i g u` (the transport equation of the CGO amplitude) in the frame
`rotHabFrame U`, the three-term split `habXHat_lapE_le_three` with
`T₁ = ∂ₗ((∂̄_e χ) u)`, `T₂ = -i (∂ₗ g) χ u` (d4, `lpchia_d4_le`) and `T₃ = -i g ∂ₗ(χ u)` (d3,
`boxSum_habV_le`) gives `‖Δφ‖²_{X̂^{-1/2}}` in terms of `‖∇φ‖₂`, `‖T₁‖₂`, the d3 norms and
`N_σ(∂ₗ g)`, with constants chosen before `τ, U, χ, u, g`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D (pd)
open scoped ENNReal ContDiff

theorem fourier_cmul (c : ℂ) (k : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x => c * k x) ξ = c * 𝓕 k ξ := by
  simp only [Real.fourier_eq]
  rw [← integral_const_mul]
  congr 1; funext v
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring

theorem negI_mul_eq (k : R3 → ℂ) :
    (fun x => -(Complex.I * k x)) = fun x => (-Complex.I) * k x := by
  funext x; ring

theorem enorm_fourier_negI_mul (k : R3 → ℂ) (ξ : R3) :
    ‖𝓕 (fun x => -(Complex.I * k x)) ξ‖ₑ = ‖𝓕 k ξ‖ₑ := by
  rw [negI_mul_eq, fourier_cmul, eNorm_mul, ← ofReal_norm (-Complex.I), norm_neg, Complex.norm_I,
    ENNReal.ofReal_one, one_mul]

/-- **Lemma lpchia in one frame.** -/
theorem lpchia_frame_le {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ (U : Rot) {χ u g : R3 → ℂ}, ContDiff ℝ ∞ χ →
      HasCompactSupport χ → ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ x, dbarE (rotHabFrame U) u x = -Complex.I * g x * u x) →
      ∀ {M0 : ℝ}, (∀ x, ‖χ x * u x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (fun y => dbarE (rotHabFrame U) (fun x => χ x * u x)
        (habV U y)) (hgt b) ≤ M) →
      habXHat τ (rotHabFrame U) (-(1 / 2)) (𝓕 (lapE fun x => χ x * u x)) ≤
        84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => χ x * u x) ξ‖ₑ ^ 2) +
          192 * (∑ l, ∫⁻ ξ, ‖𝓕 (pd l fun y => dbarE (rotHabFrame U) χ y * u y) ξ‖ₑ ^ 2) +
          48 * ∑ l, (C * (ENNReal.ofReal M0 ^ 2 + M) * habNs (habV U) σ (pd l g) +
            (C * mixLinf 2 (pd l (fun x => χ x * u x) ∘ habV U) * wMassF (habV U) σ' g) ^ 2) := by
  obtain ⟨C3, hC3, H3⟩ := boxSum_habV_le hσ0 hσσ' hσ1
  obtain ⟨C4, hC4, H4⟩ := lpchia_d4_le hσ0 hσ1
  refine ⟨C3 + 2 * ENNReal.ofReal C4, ENNReal.add_ne_top.2 ⟨hC3, ENNReal.mul_ne_top (by simp)
    ENNReal.ofReal_ne_top⟩, ?_⟩
  intro τ hτ U χ u g hχ hχc hu hg hgc ht M0 hM0 M hM
  set F := rotHabFrame U
  set φ : R3 → ℂ := fun x => χ x * u x with hφdef
  have hφ : ContDiff ℝ ∞ φ := hχ.mul hu
  have hφc : HasCompactSupport φ := hχc.mul_right
  have hM0n : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hpg : ∀ l, ContDiff ℝ ∞ (pd l g) := fun l => contDiff_pd_inf hg l
  have hpgc : ∀ l, HasCompactSupport (pd l g) := fun l => hgc.fderiv_apply (𝕜 := ℝ) _
  have hpφ : ∀ l, ContDiff ℝ ∞ (pd l φ) := fun l => contDiff_pd_inf hφ l
  set T₁ : Fin 3 → R3 → ℂ := fun l => pd l fun y => dbarE F χ y * u y
  set T₂ : Fin 3 → R3 → ℂ := fun l x => -(Complex.I * (pd l g x * φ x))
  set T₃ : Fin 3 → R3 → ℂ := fun l x => -(Complex.I * (g x * pd l φ x))
  have hT : ∀ l x, pd l (dbarE F φ) x = T₁ l x + T₂ l x + T₃ l x := by
    intro l x
    rw [pd_dbarE_mul_transport F hχ hu hgd ht l x]
    simp only [T₁, T₂, T₃, φ]; ring
  have h₁ : ∀ l, Integrable (T₁ l) := fun l =>
    integrable_pd ((contDiff_dbarE F hχ).mul hu) (hasCompactSupport_dbarE F hχc).mul_right l
  have h₂ : ∀ l, Integrable (T₂ l) := fun l => by
    refine Continuous.integrable_of_hasCompactSupport
      ((continuous_const.mul ((hpg l).continuous.mul hφ.continuous)).neg) ?_
    refine hφc.mono fun x hx => ?_
    intro h0; apply hx; simp only [T₂, h0, mul_zero, neg_zero]
  have h₃ : ∀ l, Integrable (T₃ l) := fun l => by
    refine Continuous.integrable_of_hasCompactSupport
      ((continuous_const.mul (hg.continuous.mul (hpφ l).continuous)).neg) ?_
    refine hgc.mono fun x hx => ?_
    intro h0; apply hx; simp only [T₃, h0, zero_mul, mul_zero, neg_zero]
  refine (habXHat_lapE_le_three hτ F hφ hφc h₁ h₂ h₃ hT).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hsplit : ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
      ∑ l, ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) =
      ∑ l, ((∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        ∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) + ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) := by
    simp_rw [Finset.mul_sum, mul_add]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    exact Finset.sum_congr rfl fun l _ => tsum_add
  rw [hsplit]
  refine Finset.sum_le_sum fun l _ => add_le_add ?_ ?_
  · have e : ∀ ξ, ‖𝓕 (T₂ l) ξ‖ₑ = ‖𝓕 (fun x => φ x * pd l g x) ξ‖ₑ := fun ξ => by
      rw [show T₂ l = fun x => -(Complex.I * (φ x * pd l g x)) from
        funext fun x => by simp only [T₂]; ring, enorm_fourier_negI_mul]
    simp_rw [e]
    refine (H4 F (habV U) (habV_ev0 U) (habV_ev1 U) hφ hφc (hpg l) (hpgc l) hM0 hM).trans ?_
    have e2 : ENNReal.ofReal (C4 * M0 ^ 2) = ENNReal.ofReal C4 * ENNReal.ofReal M0 ^ 2 := by
      rw [ENNReal.ofReal_mul hC4, ENNReal.ofReal_pow hM0n]
    rw [e2]
    calc (ENNReal.ofReal C4 * ENNReal.ofReal M0 ^ 2 + ENNReal.ofReal C4 * M) *
          (2 * habNs (habV U) σ (pd l g))
        = 2 * ENNReal.ofReal C4 * (ENNReal.ofReal M0 ^ 2 + M) * habNs (habV U) σ (pd l g) := by
          ring
      _ ≤ _ := by gcongr; exact le_add_self
  · refine (H3 U (T₃ l) (pd l φ) g (fun x => ?_) (h₃ l)
      (continuous_const.mul (hg.continuous.mul (hpφ l).continuous)).neg.measurable ?_
      (hg.continuous.integrable_of_hasCompactSupport hgc) hg.continuous
      (integrable_fourier_cc hg hgc)).trans ?_
    · simp only [T₃, eNorm_neg, eNorm_mul, ← ofReal_norm Complex.I, Complex.norm_I,
        ENNReal.ofReal_one, one_mul, mul_comm]; exact le_rfl
    · exact (hpφ l).continuous.measurable
    · gcongr; exact le_self_add

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
