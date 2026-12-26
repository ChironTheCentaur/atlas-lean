/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Phase3D

/-!
# Lemma h1 with the logarithm split off (q step of Theorem A, rung Q6d tail)

`lemma_h1` bounds the frame average of `‖∂ⱼ Φ_U g‖²_{L²(B)}` by `∫ h1Bound(|ξ|) |𝓕 g|²`, where
`h1Bound` grows like `log |ξ|`. Here the logarithm is split at a frequency `Λ`:

`h1Bound r ≤ h1Bound Λ + h1K · (r/Λ)^{2a} / a`   (`h1Bound_le_split`, any `0 < a`, `r ≥ 0`),

so that (`lemma_h1_split`)

`∫_{O(3)} ∫_B |∂ⱼ Φ_U g|² ≤ h1Bound Λ · ∫ |𝓕 g|² + h1K/(a Λ^{2a}) · ∫ |ξ|^{2a} |𝓕 g|²`.

The first term is `log Λ · ‖g‖₂²`; the second uses a moment of order `2a` of `g`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Complex FourierTransform
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanLemmaH1

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The constant in front of the logarithm in `h1Bound`. -/
def h1K : ℝ := 24 * kapK1 ^ 2 / (4 * π)

theorem h1K_pos : 0 < h1K := by
  have := kapK1_pos
  unfold h1K; positivity

theorem h1Bound_eq (r : ℝ) :
    h1Bound r = h1K * (1 + Real.log (1 + r ^ 2 * kapK0 ^ 2 / kapK1 ^ 2)) := by
  unfold h1Bound h1K; ring

/-- `log x² ≤ x^{2a}/a` for `x > 0`, `a > 0`. -/
theorem log_sq_le_rpow_div {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log (x ^ 2) ≤ x ^ (2 * a) / a := by
  have h1 : Real.log (x ^ (2 * a)) ≤ x ^ (2 * a) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  rw [Real.log_pow, le_div_iff₀ ha]
  push_cast
  nlinarith [Real.rpow_pos_of_pos hx (2 * a)]

/-- The pointwise split of `h1Bound` at a frequency `Λ > 0`. -/
theorem h1Bound_le_split {Λ a r : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) (hr : 0 ≤ r) :
    h1Bound r ≤ h1Bound Λ + h1K * ((r / Λ) ^ (2 * a) / a) := by
  rw [h1Bound_eq, h1Bound_eq]
  have hK := h1K_pos
  set c := kapK0 ^ 2 / kapK1 ^ 2 with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hr2 : r ^ 2 * kapK0 ^ 2 / kapK1 ^ 2 = r ^ 2 * c := by rw [hc]; ring
  have hL2 : Λ ^ 2 * kapK0 ^ 2 / kapK1 ^ 2 = Λ ^ 2 * c := by rw [hc]; ring
  rw [hr2, hL2]
  have hpos : 0 ≤ (r / Λ) ^ (2 * a) / a :=
    div_nonneg (Real.rpow_nonneg (div_nonneg hr hΛ.le) _) ha.le
  have hlogL : 0 < 1 + Λ ^ 2 * c := by positivity
  rcases le_or_gt r Λ with hrl | hrl
  · have : Real.log (1 + r ^ 2 * c) ≤ Real.log (1 + Λ ^ 2 * c) := by
      apply Real.log_le_log (by positivity)
      have : r ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hr hrl 2
      nlinarith
    nlinarith [mul_nonneg hK.le hpos]
  · have hx : 0 < r / Λ := div_pos (hΛ.trans hrl) hΛ
    have hratio : (1 + r ^ 2 * c) / (1 + Λ ^ 2 * c) ≤ (r / Λ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hlogL (by positivity)]
      have : Λ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hΛ.le hrl.le 2
      nlinarith
    have hlog : Real.log (1 + r ^ 2 * c) - Real.log (1 + Λ ^ 2 * c) ≤ Real.log ((r / Λ) ^ 2) := by
      rw [← Real.log_div (by positivity) hlogL.ne']
      exact Real.log_le_log (by positivity) hratio
    have := log_sq_le_rpow_div hx ha
    nlinarith [mul_le_mul_of_nonneg_left (hlog.trans this) hK.le]

open scoped ContDiff in
/-- **Lemma h1, split at `Λ`.** For `g ∈ C_c^∞` supported in the unit ball, `0 < Λ`, `0 < a`,
the frame average of `‖∂ⱼ Φ_U g‖²_{L²(B)}` is at most
`h1Bound Λ · ∫ |𝓕 g|² + h1K/(a Λ^{2a}) · ∫ |ξ|^{2a} |𝓕 g|²`. -/
theorem lemma_h1_split {g : R3 → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : ∀ y, 1 < ‖y‖ → g y = 0) (j : Fin 3) {Λ a : ℝ} (hΛ : 0 < Λ) (ha : 0 < a) :
    ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) 1,
        ‖pd j (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2) ∂rotRho ≤
      ENNReal.ofReal (h1Bound Λ) * (∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2) +
        ENNReal.ofReal (h1K / (a * Λ ^ (2 * a))) *
          ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * a)) * ‖𝓕 g ξ‖ₑ ^ 2 := by
  refine (lemma_h1 hg hgc hgs j).trans ?_
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hFc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgi
  have hFm : Measurable fun ξ => ‖𝓕 g ξ‖ₑ ^ 2 := hFc.eNorm.measurable.pow_const 2
  have hK := h1K_pos
  have hL0 : 0 ≤ h1Bound Λ := by
    rw [h1Bound_eq]
    have : 0 ≤ Real.log (1 + Λ ^ 2 * kapK0 ^ 2 / kapK1 ^ 2) :=
      Real.log_nonneg (by have := kapK1_pos; nlinarith [show 0 ≤ Λ ^ 2 * kapK0 ^ 2 / kapK1 ^ 2 by positivity])
    positivity
  have hpt : ∀ ξ : R3, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 g ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (h1Bound Λ) * ‖𝓕 g ξ‖ₑ ^ 2 +
        ENNReal.ofReal (h1K / (a * Λ ^ (2 * a))) *
          (ENNReal.ofReal (‖ξ‖ ^ (2 * a)) * ‖𝓕 g ξ‖ₑ ^ 2) := by
    intro ξ
    have hs := h1Bound_le_split hΛ ha (norm_nonneg ξ)
    have hrw : h1K * ((‖ξ‖ / Λ) ^ (2 * a) / a) = h1K / (a * Λ ^ (2 * a)) * ‖ξ‖ ^ (2 * a) := by
      rw [Real.div_rpow (norm_nonneg ξ) hΛ.le]
      have : 0 < Λ ^ (2 * a) := Real.rpow_pos_of_pos hΛ _
      field_simp
    rw [hrw] at hs
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
      ← ENNReal.ofReal_add hL0 (by positivity)]
    gcongr
  have hm2 : Measurable fun ξ : R3 => ENNReal.ofReal (‖ξ‖ ^ (2 * a)) * ‖𝓕 g ξ‖ₑ ^ 2 :=
    ((measurable_norm.pow_const _).ennreal_ofReal).mul hFm
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_add_left (hFm.const_mul _), lintegral_const_mul _ hFm,
    lintegral_const_mul _ hm2]

end MathlibExt.Analysis.Scattering.HabermanLemmaH1
