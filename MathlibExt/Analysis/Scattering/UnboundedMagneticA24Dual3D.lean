/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D

/-!
# Duality and localization in Haberman's `X^{±1/2}` spaces (rung A2-4a)

Plan: `haberman-mag-stab-3d/a2/d5c/D5C_A24_PLAN.md`. Theorem A is **possibly new**; this file is one
step of its A-part source bound, not the theorem.

* `habXdot_le_habX`: `Ẋ^b ≤ X^b` for `b ≥ 0`;
* `habX_schwartzMul_le`: `‖θ w‖²_{X^{1/2}} ≤ C ‖w‖²_{X^{1/2}}` for a Schwartz cutoff `θ`,
  `τ ≥ 1`
  (from Haberman's Lemma 6.1, `habermanLemma61`);
* `enorm_integral_conj_mul_le`: `|∫ conj f · w| ≤ ‖f̂‖_{X^{-1/2}} ‖w‖_{X^{1/2}}`
  (Plancherel and Cauchy–Schwarz with the weight `(|p_ζ| + τ)^{∓1/2}`). This pairs the
  `conj(Δa)` term of the source with the test function.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Real
open scoped ENNReal FourierTransform ComplexConjugate InnerProductSpace SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanLocalization3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D


/-- `Ẋ^b ≤ X^b` for `b ≥ 0`. -/
theorem habXdot_le_habX {τ : ℝ} (F : HabFrame) {b : ℝ} (hb : 0 ≤ b) (u : 𝓢(R3, ℂ)) :
    habXdot τ F b u ≤ habX τ F b u := by
  unfold habXdot habX habXdotHat habXHat
  gcongr with ξ
  exact le_self_add

/-- **Localization**: `‖θ w‖²_{X^{1/2}} ≤ C ‖w‖²_{X^{1/2}}` for a Schwartz cutoff `θ`,
`τ ≥ 1`. -/
theorem habX_schwartzMul_le (θ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (w : 𝓢(R3, ℂ)),
      habX τ F (1 / 2) (HabermanLocalizedSmall3D.schwartzMul θ w) ≤
        ENNReal.ofReal C * habX τ F (1 / 2) w := by
  obtain ⟨C, hC, h⟩ := habermanLemma61 θ
  refine ⟨C, hC, fun τ hτ F w => (h τ hτ F w _
    (HabermanLocalizedSmall3D.schwartzMul_apply θ w)).trans ?_⟩
  gcongr
  exact habXdot_le_habX F (by norm_num) w

/-- **Duality** `|⟨f, w⟩| ≤ ‖f‖_{X^{-1/2}} ‖w‖_{X^{1/2}}` (Plancherel + Cauchy–Schwarz with the
weight `(|p_ζ| + τ)^{∓1/2}`). -/
theorem enorm_integral_conj_mul_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (f w : 𝓢(R3, ℂ)) :
    ‖∫ x, conj (f x) * w x‖ₑ ≤
      habXHat τ F (-(1 / 2)) ⇑(𝓕 f : 𝓢(R3, ℂ)) ^ (1 / 2 : ℝ) *
        habX τ F (1 / 2) w ^ (1 / 2 : ℝ) := by
  set W : R3 → ℝ≥0∞ := fun ξ => ‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ with hW
  have hW0 : ∀ ξ, W ξ ≠ 0 := fun ξ => by
    simp only [W]; exact (ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hτ) le_add_self))
  have hWt : ∀ ξ, W ξ ≠ ⊤ := fun ξ => by simp only [W]; finiteness
  have e1 : ∫ x, conj (f x) * w x =
      ∫ ξ, ⟪(𝓕 f : 𝓢(R3, ℂ)) ξ, (𝓕 w : 𝓢(R3, ℂ)) ξ⟫_ℂ := by
    rw [SchwartzMap.integral_inner_fourier_fourier]
    simp [RCLike.inner_apply, mul_comm]
  rw [e1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hpt : ∀ ξ, ‖⟪(𝓕 f : 𝓢(R3, ℂ)) ξ, (𝓕 w : 𝓢(R3, ℂ)) ξ⟫_ℂ‖ₑ ≤
      (W ξ ^ (-(1 / 2) : ℝ) * ‖(𝓕 f : 𝓢(R3, ℂ)) ξ‖ₑ) *
        (W ξ ^ (1 / 2 : ℝ) * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ₑ) := by
    intro ξ
    have h1 : W ξ ^ (-(1 / 2) : ℝ) * W ξ ^ (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.rpow_add _ _ (hW0 ξ) (hWt ξ)]; norm_num
    apply le_of_eq
    calc ‖⟪(𝓕 f : 𝓢(R3, ℂ)) ξ, (𝓕 w : 𝓢(R3, ℂ)) ξ⟫_ℂ‖ₑ
        = ‖(𝓕 f : 𝓢(R3, ℂ)) ξ‖ₑ * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ₑ := by
          simp [RCLike.inner_apply, eNorm_mul, mul_comm]
      _ = (W ξ ^ (-(1 / 2) : ℝ) * W ξ ^ (1 / 2 : ℝ)) *
          (‖(𝓕 f : 𝓢(R3, ℂ)) ξ‖ₑ * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ₑ) := by
            rw [h1, one_mul]
      _ = (W ξ ^ (-(1 / 2) : ℝ) * ‖(𝓕 f : 𝓢(R3, ℂ)) ξ‖ₑ) *
          (W ξ ^ (1 / 2 : ℝ) * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ₑ) := by ring
  refine (lintegral_mono hpt).trans ?_
  have hm : ∀ g : 𝓢(R3, ℂ), ∀ c : ℝ,
      AEMeasurable (fun ξ => W ξ ^ c * ‖g ξ‖ₑ) := by
    intro g c
    have : Measurable W := by
      simp only [W]
      exact (HabermanCGOSpaces3D.continuous_habSym_freq τ F).measurable.eNorm.add measurable_const
    exact ((this.pow_const c).mul g.continuous.measurable.eNorm).aemeasurable
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two (hm _ _) (hm _ _)).trans
    (le_of_eq ?_)
  unfold habX habXHat
  congr 2
  · refine lintegral_congr fun ξ => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num [W]
  · refine lintegral_congr fun ξ => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num [W]

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24Dual3D
