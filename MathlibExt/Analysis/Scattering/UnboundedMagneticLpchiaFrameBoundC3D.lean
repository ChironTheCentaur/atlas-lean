/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaFrameBound3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaTransport3D

/-!
# Lemma lpchia in one frame, conjugate form (rung A2-3d-5b)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Lemma lpchia (arXiv 1512.01580), not the theorem.

The CGO amplitude solves the transport equation for the conjugate operator,
`∂̄ᶜ_e u = -i g u` (`dbarEc_amp_transport`). `∂̄ᶜ_e` is `∂̄` of the frame `(e₁, -e₂)`
(`habFrameC`), whose boxes are those of `e`, and whose frame isometry is `rotU U`. So
`lpchia_frame_le_c` is `lpchia_frame_le` with `∂̄ᶜ_e`, the slices taken along `rotU U`.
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

/-- the frame `(e₁, -e₂)`: its `∂̄` is `∂̄ᶜ_e`. -/
def habFrameC (F : HabFrame) : HabFrame where
  e1 := F.e1
  e2 := -F.e2
  norm_e1 := F.norm_e1
  norm_e2 := by rw [norm_neg, F.norm_e2]
  inner_e1_e2 := by rw [inner_neg_right, F.inner_e1_e2, neg_zero]

theorem dbarE_habFrameC (F : HabFrame) (φ : R3 → ℂ) : dbarE (habFrameC F) φ = dbarEc F φ := by
  funext x
  simp only [dbarE, dbarEc, conj_dbarC]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dbarC, habFrameC, PiLp.neg_apply, Complex.ofReal_neg]
  ring

theorem boxSet_habFrameC (F : HabFrame) (q : ℕ × ℕ) : boxSet (habFrameC F) q = boxSet F q := by
  ext ξ; simp only [boxSet, habFrameC, inner_neg_left, abs_neg, Set.mem_ofPred_eq]

theorem rotU_ev0 (U : Rot) : rotU U (ev 0) = (habFrameC (rotHabFrame U)).e1 := by
  change rotU U (ev 0) = (rotHabFrame U).e1
  rw [← habV_ev0]; simp only [habV, LinearIsometryEquiv.trans_apply, reflE2_ev0]

theorem rotU_ev1 (U : Rot) : rotU U (ev 1) = (habFrameC (rotHabFrame U)).e2 := by
  change rotU U (ev 1) = -(rotHabFrame U).e2
  rw [← habV_ev1]; simp only [habV, LinearIsometryEquiv.trans_apply, reflE2_ev1, map_neg, neg_neg]

theorem habNs_rotU (U : Rot) (σ : ℝ) (h : R3 → ℂ) : habNs (rotU U) σ h = habNs (habV U) σ h := by
  have h0 : rotU U (ev 0) = habV U (ev 0) := by
    simp only [habV, LinearIsometryEquiv.trans_apply, reflE2_ev0]
  have h1 : rotU U (ev 1) = -habV U (ev 1) := by
    simp only [habV, LinearIsometryEquiv.trans_apply, reflE2_ev1, map_neg, neg_neg]
  simp only [habNs, habNsWt, h0, h1, inner_neg_left, neg_sq]

/-- **Lemma lpchia in one frame**, for the transport equation of the conjugate operator. -/
theorem lpchia_frame_le_c {σ σ' : ℝ} (hσ0 : 0 < σ) (hσσ' : σ < σ') (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ (U : Rot) {χ u g : R3 → ℂ}, ContDiff ℝ ∞ χ →
      HasCompactSupport χ → ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ x, dbarEc (rotHabFrame U) u x = -Complex.I * g x * u x) →
      ∀ {M0 : ℝ}, (∀ x, ‖χ x * u x‖ ≤ M0) →
      ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (fun y => dbarEc (rotHabFrame U) (fun x => χ x * u x)
        (rotU U y)) (hgt b) ≤ M) →
      habXHat τ (rotHabFrame U) (-(1 / 2)) (𝓕 (lapE fun x => χ x * u x)) ≤
        84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => χ x * u x) ξ‖ₑ ^ 2) +
          192 * (∑ l, ∫⁻ ξ, ‖𝓕 (pd l fun y => dbarEc (rotHabFrame U) χ y * u y) ξ‖ₑ ^ 2) +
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
  set T₁ : Fin 3 → R3 → ℂ := fun l => pd l fun y => dbarEc F χ y * u y
  set T₂ : Fin 3 → R3 → ℂ := fun l x => -(Complex.I * (pd l g x * φ x))
  set T₃ : Fin 3 → R3 → ℂ := fun l x => -(Complex.I * (g x * pd l φ x))
  have hT : ∀ l x, pd l (dbarEc F φ) x = T₁ l x + T₂ l x + T₃ l x := by
    intro l x
    rw [pd_dbarEc_mul_transport F hχ hu hgd ht l x]
    simp only [T₁, T₂, T₃, φ]; ring
  have h₁ : ∀ l, Integrable (T₁ l) := fun l =>
    integrable_pd ((contDiff_dbarEc F hχ).mul hu) (hasCompactSupport_dbarEc F hχc).mul_right l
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
  refine (habXHat_lapE_le_three_c hτ F hφ hφc h₁ h₂ h₃ hT).trans ?_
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
    have hM' : ∀ b, sliceP 2 (fun y => dbarE (habFrameC F) φ (rotU U y)) (hgt b) ≤ M := by
      intro b; rw [dbarE_habFrameC]; exact hM b
    have H := H4 (habFrameC F) (rotU U) (rotU_ev0 U) (rotU_ev1 U) hφ hφc (hpg l) (hpgc l) hM0 hM'
    simp only [boxSet_habFrameC, habNs_rotU] at H
    refine H.trans ?_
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
