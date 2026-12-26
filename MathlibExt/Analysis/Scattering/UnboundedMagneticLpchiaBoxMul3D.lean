/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaBox3D
public import MathlibExt.Analysis.Scattering.HabermanLpchiaL13D

/-!
# Box sums of a product (rung A2-3d-3a of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_PLAN.md`. Theorem A is **possibly new**; this file is one
step of Haberman's Lemma lpchia (arXiv 1512.01580), not the theorem.

For `|H| ≤ |A||G|`, in a frame `V` with `V e₁ = F.e1`, `V e₂ = F.e2`:
`∑_{i,j} 2^{-i-j} ∫_{box i j} |Ĥ|² ≤ (1 − 2^{-σ})^{-2} (C_box ‖A‖_{L^∞L²} ‖G‖_{L²L^{2/(1−σ)}})²`.
Per box: the box indicator is below the smooth box symbol (`1 ≤ |𝓕kᵢ|` on `[-1, 1]`), then
Plancherel and box Bernstein (`box_bernstein_frame`, T1).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanLpchiaL13D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open scoped ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The box scale `2^i / (2π)`. -/
def boxScale (i : ℕ) : ℝ := (2 : ℝ) ^ i / (2 * π)

theorem boxScale_pos (i : ℕ) : 0 < boxScale i := by
  unfold boxScale; positivity

theorem eLpNorm_two_pow_two {f : R3 → ℂ} (hf : AEStronglyMeasurable f) :
    eLpNorm f 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_mul]
  norm_num

/-- **One box.** `∫_{box q} |Ĥ|² ≤ (C_box (μl)^{1/2−σ/2} ‖A‖_{L^∞L²} ‖G‖_{L²L^r})²`. -/
theorem lintegral_box_le (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3) (hV0 : V (ev 0) = F.e1)
    (hV1 : V (ev 1) = F.e2) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {k1 k2 : ℝ → ℂ}
    (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1) (hk2m : Measurable k2)
    (hk1b : ∀ t : ℝ, |t| ≤ 1 → 1 ≤ ‖𝓕 k1 t‖) (hk2b : ∀ t : ℝ, |t| ≤ 1 → 1 ≤ ‖𝓕 k2 t‖)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Integrable H) (hHm : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) (q : ℕ × ℕ) :
    ∫⁻ ξ in boxSet F q, ‖𝓕 H ξ‖ₑ ^ 2 ≤
      (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 *
        ENNReal.ofReal (boxScale q.1 * boxScale q.2) ^ (1 / 2 - σ / 2) *
          mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) ^ 2 := by
  set μ := boxScale q.1
  set l := boxScale q.2
  have hμ : 0 < μ := boxScale_pos _
  have hl : 0 < l := boxScale_pos _
  set B := planeConvF V (scaleK μ l k1 k2) H
  have hKi : Integrable (scaleK μ l k1 k2) := by
    unfold scaleK
    exact ((hk1.comp_mul_left' hμ.ne').const_mul _).mul_prod
      ((hk2.comp_mul_left' hl.ne').const_mul _)
  have hKm := measurable_scaleK (μ := μ) (l := l) hk1m hk2m
  have hBi : Integrable B := integrable_planeConvF V hKi hKm hH hHm
  have hBm : Measurable B := measurable_planeConvF V hKm hHm
  have hT1 := box_bernstein_frame V hσ0 hσ1 hμ hl hk1m hk2m hHAG hHm hA hG
  have hBe : eLpNorm B 2 volume = (∫⁻ x, ‖B x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hBm.aestronglyMeasurable]
    norm_num
  set R := boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
        mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)
  rw [← hBe] at hT1
  have hFB := fourier_planeConvF_scaleK V hμ hl hk1 hk2 hk1m hk2m hH hHm
  by_cases hR : R = ⊤
  · rw [hR, ENNReal.top_pow two_ne_zero]; exact le_top
  have hB2 : MemLp B 2 := lt_of_le_of_lt hT1 (lt_top_iff_ne_top.2 hR)
  have hc : Continuous (𝓕 B) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hBi
  -- pointwise on the box
  have hpt : ∀ ξ ∈ boxSet F q, ‖𝓕 H ξ‖ₑ ^ 2 ≤ ‖𝓕 B ξ‖ₑ ^ 2 := by
    intro ξ hξ
    have h1 : |inner ℝ (V (ev 0)) ξ / μ| ≤ 1 := by
      rw [hV0, abs_div, abs_of_pos hμ, div_le_one hμ]
      have := hξ.1
      rw [freq, inner_smul_right, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
      simp only [μ, boxScale]
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : |inner ℝ (V (ev 1)) ξ / l| ≤ 1 := by
      rw [hV1, abs_div, abs_of_pos hl, div_le_one hl]
      have := hξ.2
      rw [freq, inner_smul_right, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
      simp only [l, boxScale]
      rw [le_div_iff₀ (by positivity)]; linarith
    rw [hFB ξ]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul (hk1b _ h1) (hk2b _ h2) zero_le_one (norm_nonneg _)
    nlinarith [norm_nonneg (𝓕 H ξ)]
  calc ∫⁻ ξ in boxSet F q, ‖𝓕 H ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ in boxSet F q, ‖𝓕 B ξ‖ₑ ^ 2 :=
        setLIntegral_mono (by fun_prop) hpt
    _ ≤ ∫⁻ ξ, ‖𝓕 B ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = eLpNorm (𝓕 B) 2 volume ^ (2 : ℝ) := by
        rw [eLpNorm_two_pow_two hc.aestronglyMeasurable]; norm_cast
    _ = eLpNorm B 2 volume ^ (2 : ℝ) := by rw [eLpNorm_two_fourier hBi hB2]
    _ ≤ R ^ (2 : ℝ) := by gcongr
    _ = R ^ 2 := by norm_cast

theorem two_pow_inv_mul_boxScale_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (q : ℕ × ℕ) :
    ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
        (ENNReal.ofReal (boxScale q.1 * boxScale q.2) ^ (1 / 2 - σ / 2)) ^ 2 ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-σ)) ^ q.1 * ENNReal.ofReal ((2 : ℝ) ^ (-σ)) ^ q.2 := by
  set n := q.1 + q.2
  have hb : boxScale q.1 * boxScale q.2 = (2 : ℝ) ^ n / (2 * π) ^ 2 := by
    simp only [boxScale, n, pow_add]; ring
  have hb0 : 0 ≤ boxScale q.1 * boxScale q.2 := (mul_pos (boxScale_pos _) (boxScale_pos _)).le
  have hble : boxScale q.1 * boxScale q.2 ≤ (2 : ℝ) ^ n := by
    rw [hb]
    refine div_le_self (by positivity) ?_
    nlinarith [Real.pi_gt_three]
  have e1 : (ENNReal.ofReal (boxScale q.1 * boxScale q.2) ^ (1 / 2 - σ / 2)) ^ 2 =
      ENNReal.ofReal ((boxScale q.1 * boxScale q.2) ^ (1 - σ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hb0 (by linarith), ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hb0]
    congr 2; push_cast; ring
  have e2 : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
  have e3 : ENNReal.ofReal ((2 : ℝ) ^ (-σ)) ^ q.1 * ENNReal.ofReal ((2 : ℝ) ^ (-σ)) ^ q.2 =
      ENNReal.ofReal (((2 : ℝ) ^ n) ^ (-σ)) := by
    rw [← pow_add, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  rw [e1, e2, e3, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc ((2 : ℝ) ^ n)⁻¹ * (boxScale q.1 * boxScale q.2) ^ (1 - σ)
      ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ (1 - σ) := by
        gcongr
    _ = ((2 : ℝ) ^ n) ^ (-σ) := by
        rw [Real.rpow_sub h2n, Real.rpow_one, Real.rpow_neg h2n.le]
        field_simp

/-- **A2-3d-3a, the box sum of a product.** -/
theorem boxSum_le (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3) (hV0 : V (ev 0) = F.e1)
    (hV1 : V (ev 1) = F.e2) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {k1 k2 : ℝ → ℂ}
    (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1) (hk2m : Measurable k2)
    (hk1b : ∀ t : ℝ, |t| ≤ 1 → 1 ≤ ‖𝓕 k1 t‖) (hk2b : ∀ t : ℝ, |t| ≤ 1 → 1 ≤ ‖𝓕 k2 t‖)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Integrable H) (hHm : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∫⁻ ξ in boxSet F q, ‖𝓕 H ξ‖ₑ ^ 2 ≤
      ((1 - ENNReal.ofReal ((2 : ℝ) ^ (-σ)))⁻¹) ^ 2 *
        (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * mixLinf 2 (A ∘ V) *
          mixLpq 2 (2 / (1 - σ)) (G ∘ V)) ^ 2 := by
  set K := boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * mixLinf 2 (A ∘ V) *
    mixLpq 2 (2 / (1 - σ)) (G ∘ V)
  set r := ENNReal.ofReal ((2 : ℝ) ^ (-σ))
  have hq : ∀ q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∫⁻ ξ in boxSet F q, ‖𝓕 H ξ‖ₑ ^ 2 ≤
      r ^ q.1 * r ^ q.2 * K ^ 2 := by
    intro q
    have hb := lintegral_box_le F V hV0 hV1 hσ0 hσ1 hk1 hk2 hk1m hk2m hk1b hk2b
      hHAG hH hHm hA hG q
    calc ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * ∫⁻ ξ in boxSet F q, ‖𝓕 H ξ‖ₑ ^ 2
        ≤ ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ * (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 *
          ENNReal.ofReal (boxScale q.1 * boxScale q.2) ^ (1 / 2 - σ / 2) *
            mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) ^ 2 := by gcongr
      _ ≤ _ := ?_
    have e : (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 *
        ENNReal.ofReal (boxScale q.1 * boxScale q.2) ^ (1 / 2 - σ / 2) *
          mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) ^ 2 =
        (ENNReal.ofReal (boxScale q.1 * boxScale q.2) ^ (1 / 2 - σ / 2)) ^ 2 * K ^ 2 := by
      simp only [K]; ring
    rw [e, ← mul_assoc]
    exact mul_le_mul_left (two_pow_inv_mul_boxScale_le hσ0 hσ1 q) _
  refine (ENNReal.tsum_le_tsum hq).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_prod (f := fun a b => r ^ a * r ^ b)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
