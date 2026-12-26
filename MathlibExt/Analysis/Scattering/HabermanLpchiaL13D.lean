/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Haberman's Lemma lpchia: the low-modulation `λ > μ` term (L1)

Haberman, arXiv 1512.01580, H:l.858-869. Any operator whose Fourier symbol is dominated by
`c 𝓕k₁(⟨V e₁, ξ⟩/μ) 𝓕k₂(⟨V e₂, ξ⟩/l)` times `|𝓕 H|` (a constant `c ≥ 0`) obeys the box
Bernstein bound `box_bernstein_frame` (Plancherel): for `|H| ≤ |A||G|`,
`‖T‖₂ ≤ c C (μl)^{1/2−σ/2} ‖A‖_{L^∞_{e₃}L²_{e₁₂}} ‖G‖_{L²_{e₃}L^{2/(1−σ)}_{e₁₂}}`.
`lpchia_L1` is the form with the prefactor `μ^{-1/2} l^{-1/2}`, as consumed by A2:
`(μl)^{-1/2} ‖T‖₂ ≤ c C (μl)^{-σ/2} ‖A‖ ‖G‖`.
-/

@[expose] public noncomputable section

open MeasureTheory Real FourierTransform
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanLpchiaL13D

open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

theorem integrable_planeConv {K : ℝ × ℝ → ℂ} (hK : Integrable K) (hKm : Measurable K)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) : Integrable (planeConv K f) := by
  have hm : Measurable (fun p : R3 × (ℝ × ℝ) => K p.2 * f (p.1 - pl p.2)) :=
    (hKm.comp measurable_snd).mul
      (hfm.comp (measurable_fst.sub (measurable_pl.comp measurable_snd)))
  have hint : Integrable (fun p : R3 × (ℝ × ℝ) => K p.2 * f (p.1 - pl p.2))
      (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact (hf.comp_sub_right (pl t)).const_mul (K t)
    · simp_rw [norm_mul]
      have : ∀ t : ℝ × ℝ, ∫ x, ‖K t‖ * ‖f (x - pl t)‖ = ‖K t‖ * ∫ x, ‖f x‖ := fun t => by
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖f x‖)]
      simp_rw [this]
      exact hK.norm.mul_const _
  exact hint.integral_prod_left

theorem integrable_planeConvF (V : R3 ≃ₗᵢ[ℝ] R3) {K : ℝ × ℝ → ℂ} (hK : Integrable K)
    (hKm : Measurable K) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    Integrable (planeConvF V K f) := by
  have hfV : Integrable (f ∘ V) :=
    (V.measurePreserving.integrable_comp_emb V.toHomeomorph.measurableEmbedding).2 hf
  rw [planeConvF_eq]
  exact (V.symm.measurePreserving.integrable_comp_emb
    V.symm.toHomeomorph.measurableEmbedding).2
    (integrable_planeConv hK hKm hfV (hfm.comp V.continuous.measurable))

theorem measurable_planeConvF (V : R3 ≃ₗᵢ[ℝ] R3) {K : ℝ × ℝ → ℂ} (hKm : Measurable K)
    {f : R3 → ℂ} (hfm : Measurable f) : Measurable (planeConvF V K f) := by
  rw [planeConvF_eq]
  exact (measurable_planeConv hKm (hfm.comp V.continuous.measurable)).comp
    V.symm.continuous.measurable

/-- **Symbol domination**: if `|𝓕(T)| ≤ c · |box symbol| · |𝓕 H|`, then `T` obeys T1. -/
theorem eLpNorm_le_box {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (V : R3 ≃ₗᵢ[ℝ] R3) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1)
    (hk2m : Measurable k2) {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Integrable H) (hHm : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ)
    {T : R3 → ℂ} (hT : Integrable T) (hT2 : MemLp T 2) {c : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ ξ, ‖𝓕 T ξ‖ ≤
      c * ‖𝓕 k1 (inner ℝ (V (ev 0)) ξ / μ) * 𝓕 k2 (inner ℝ (V (ev 1)) ξ / l)‖ * ‖𝓕 H ξ‖) :
    eLpNorm T 2 volume ≤ ENNReal.ofReal c *
      (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
        mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) := by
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
  · rw [hR]
    rcases hc.lt_or_eq with hc0 | hc0
    · rw [ENNReal.mul_top (by simpa using hc0)]; exact le_top
    · subst hc0
      have h0 : eLpNorm (𝓕 T) 2 volume = 0 := by
        refine le_antisymm ?_ zero_le
        calc eLpNorm (𝓕 T) 2 volume ≤ eLpNorm (0 : R3 → ℂ) 2 volume := by
              refine eLpNorm_mono_eNorm (memLp_two_fourier hT hT2).aestronglyMeasurable
                fun ξ => ?_
              have h := hsym ξ
              rw [zero_mul, zero_mul] at h
              rw [Pi.zero_apply, eNorm_zero, ← ofReal_norm]
              simpa using h
          _ = 0 := eLpNorm_zero
      rw [← eLpNorm_two_fourier hT hT2, h0]; exact zero_le
  have hB2 : MemLp B 2 := lt_of_le_of_lt hT1 (lt_top_iff_ne_top.2 hR)
  calc eLpNorm T 2 volume = eLpNorm (𝓕 T) 2 volume := (eLpNorm_two_fourier hT hT2).symm
    _ ≤ eLpNorm ((c : ℂ) • 𝓕 B) 2 volume := by
        refine eLpNorm_mono_eNorm (memLp_two_fourier hT hT2).aestronglyMeasurable fun ξ => ?_
        rw [Pi.smul_apply, hFB ξ, ← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((hsym ξ).trans (le_of_eq ?_))
        rw [norm_smul, norm_mul (_ * _) (𝓕 H ξ), Complex.norm_real, Real.norm_of_nonneg hc]
        ring
    _ = ENNReal.ofReal c * eLpNorm (𝓕 B) 2 volume := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]
    _ = ENNReal.ofReal c * eLpNorm B 2 volume := by rw [eLpNorm_two_fourier hBi hB2]
    _ ≤ ENNReal.ofReal c * R := by gcongr

/-- **L1 (frozen form for A2)**: `(μl)^{-1/2} ‖T‖₂ ≤ c C (μl)^{-σ/2} ‖A‖_{L^∞L²} ‖G‖_{L²L^r}`,
`r = 2/(1−σ)`, in the frame `V`, for every `T` whose symbol is dominated by `c` times the box
symbol times `|𝓕 H|`. -/
theorem lpchia_L1 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (V : R3 ≃ₗᵢ[ℝ] R3) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1)
    (hk2m : Measurable k2) {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Integrable H) (hHm : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ)
    {T : R3 → ℂ} (hT : Integrable T) (hT2 : MemLp T 2) {c : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ ξ, ‖𝓕 T ξ‖ ≤
      c * ‖𝓕 k1 (inner ℝ (V (ev 0)) ξ / μ) * 𝓕 k2 (inner ℝ (V (ev 1)) ξ / l)‖ * ‖𝓕 H ξ‖) :
    ENNReal.ofReal (μ * l) ^ (-(1 / 2 : ℝ)) * eLpNorm T 2 volume ≤ ENNReal.ofReal c *
      (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (-(σ / 2)) *
        mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) := by
  have h := eLpNorm_le_box V hσ0 hσ1 hμ hl hk1 hk2 hk1m hk2m hHAG hH hHm hA hG hT hT2 hc hsym
  have hX0 : ENNReal.ofReal (μ * l) ≠ 0 := by simpa using mul_pos hμ hl
  calc ENNReal.ofReal (μ * l) ^ (-(1 / 2 : ℝ)) * eLpNorm T 2 volume
      ≤ ENNReal.ofReal (μ * l) ^ (-(1 / 2 : ℝ)) * (ENNReal.ofReal c *
        (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
          mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V))) := by gcongr
    _ = _ := by
        have : ENNReal.ofReal (μ * l) ^ (-(1 / 2 : ℝ)) *
            ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) = ENNReal.ofReal (μ * l) ^ (-(σ / 2)) := by
          rw [← ENNReal.rpow_add _ _ hX0 ENNReal.ofReal_ne_top]; ring_nf
        calc _ = ENNReal.ofReal c * (boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 *
              (ENNReal.ofReal (μ * l) ^ (-(1 / 2 : ℝ)) *
                ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2)) *
              mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V)) := by ring
          _ = _ := by rw [this]

end MathlibExt.Analysis.Scattering.HabermanLpchiaL13D
