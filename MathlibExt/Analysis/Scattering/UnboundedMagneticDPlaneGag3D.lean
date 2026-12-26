/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D

/-!
# Piece (d1): the plane fractional Plancherel bound for `wMassF`

For a frame `V` let `planeV V w = Re w • V e₀ + Im w • V e₁` (`w : ℂ`), and
`etaV V ξ = ⟪V e₀, ξ⟫ + i ⟪V e₁, ξ⟫`, so `⟪planeV V w, ξ⟫ = ⟪w, etaV V ξ⟫_ℝ` and
`wtF V σ' ξ = (1 + |etaV V ξ|²)^{σ'}`.

* `kernel2_ge`: `kerC2 |η|^{2r} ≤ ∫_ℂ |e(⟪w, η⟫) − 1|² / |w|^{2+2r}`.
* `lintegral_rpow_eta_le`: `kerC2 ∫ |etaV V ξ|^{2r} |𝓕 g|² ≤ ∫_ℂ ‖g(· + planeV V w) − g‖₂² / |w|^{2+2r}`.
* `wMassF_sq_le`: for `0 < σ' ≤ 1`,
  `wMassF V σ' g² ≤ ‖g‖₂² + kerC2⁻¹ ∫_ℂ ‖g(· + planeV V w) − g‖₂² / |w|^{2+2σ'}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDPlaneGag3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The plane of the frame `V`, parametrized by `ℂ`. -/
def planeV (V : R3 ≃ₗᵢ[ℝ] R3) (w : ℂ) : R3 := w.re • V (ev 0) + w.im • V (ev 1)

/-- The in-plane frequency of `ξ` in the frame `V`. -/
def etaV (V : R3 ≃ₗᵢ[ℝ] R3) (ξ : R3) : ℂ := ⟨inner ℝ (V (ev 0)) ξ, inner ℝ (V (ev 1)) ξ⟩

theorem inner_planeV (V : R3 ≃ₗᵢ[ℝ] R3) (w : ℂ) (ξ : R3) :
    inner ℝ (planeV V w) ξ = inner ℝ w (etaV V ξ) := by
  simp only [planeV, etaV, inner_add_left, inner_smul_left, conj_trivial, Complex.inner]
  simp; ring

theorem norm_etaV_sq (V : R3 ≃ₗᵢ[ℝ] R3) (ξ : R3) :
    ‖etaV V ξ‖ ^ 2 = inner ℝ (V (ev 0)) ξ ^ 2 + inner ℝ (V (ev 1)) ξ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [etaV]; ring

theorem continuous_etaV (V : R3 ≃ₗᵢ[ℝ] R3) : Continuous (etaV V) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.inner continuous_id).prodMk (continuous_const.inner continuous_id))

/-- The constant `vol(B₁ ⊆ ℂ)/16`. -/
def kerC2 : ℝ≥0∞ := ENNReal.ofReal (1 / 16) * volume (ball (0 : ℂ) 1)

theorem kerC2_ne_zero : kerC2 ≠ 0 := by
  unfold kerC2
  exact mul_ne_zero (by norm_num) (measure_ball_pos volume 0 one_pos).ne'

theorem kerC2_ne_top : kerC2 ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

theorem kernel2_ge {r : ℝ} (hr : 0 < r) (η : ℂ) :
    kerC2 * ENNReal.ofReal (‖η‖ ^ (2 * r)) ≤
      ∫⁻ w : ℂ, ‖(𝐞 (inner ℝ w η) : ℂ) - 1‖ₑ ^ (2 : ℝ) / ‖w‖ₑ ^ (2 + 2 * r) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp [Real.zero_rpow (by positivity : (2 * r) ≠ 0)]
  set a := ‖η‖ with ha_def
  have ha : 0 < a := norm_pos_iff.2 hη
  set c : ℂ := (2 * a ^ 2)⁻¹ • η
  set ρ : ℝ := (4 * a)⁻¹
  have hρ : 0 < ρ := by positivity
  have hcη : inner ℝ c η = 1 / 2 := by
    have ha2 : a ^ 2 ≠ 0 := by positivity
    simp only [c, inner_smul_left, real_inner_self_eq_norm_sq, ← ha_def, conj_trivial]
    field_simp
  have hc : ‖c‖ = (2 * a)⁻¹ := by
    simp only [c, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * a ^ 2)⁻¹),
      ← ha_def]
    field_simp
  have hpt : (ball c ρ).indicator (fun _ => ENNReal.ofReal (a ^ (2 + 2 * r))) ≤
      fun w => ‖(𝐞 (inner ℝ w η) : ℂ) - 1‖ₑ ^ (2 : ℝ) / ‖w‖ₑ ^ (2 + 2 * r) := by
    intro w
    by_cases hw : w ∈ ball c ρ
    · rw [indicator_of_mem hw]
      rw [mem_ball, dist_eq_norm] at hw
      have hin : |inner ℝ (w - c) η| ≤ 1 / 4 := by
        calc |inner ℝ (w - c) η| ≤ ‖w - c‖ * a := abs_real_inner_le_norm _ _
          _ ≤ ρ * a := by gcongr
          _ = 1 / 4 := by simp only [ρ]; field_simp
      have hsplit : inner ℝ w η = 1 / 2 + inner ℝ (w - c) η := by
        rw [inner_sub_left, hcη]; ring
      have h1 : 1 ≤ ‖(𝐞 (inner ℝ w η) : ℂ) - 1‖ :=
        one_le_norm_fourierChar_sub_one (by rw [hsplit]; linarith [neg_abs_le (inner ℝ (w - c) η)])
          (by rw [hsplit]; linarith [le_abs_self (inner ℝ (w - c) η)])
      have hwn : ‖w‖ ≤ a⁻¹ := by
        calc ‖w‖ ≤ ‖w - c‖ + ‖c‖ := norm_le_norm_sub_add w c
          _ ≤ ρ + (2 * a)⁻¹ := by rw [hc]; linarith
          _ ≤ a⁻¹ := by simp only [ρ]; rw [mul_inv, mul_inv]; nlinarith [inv_pos.2 ha]
      have hnum : (1 : ℝ≥0∞) ≤ ‖(𝐞 (inner ℝ w η) : ℂ) - 1‖ₑ ^ (2 : ℝ) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow h1 (by norm_num))
      have hden : ‖w‖ₑ ^ (2 + 2 * r) ≤ (ENNReal.ofReal (a ^ (2 + 2 * r)))⁻¹ := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
          ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.inv_rpow ha.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hwn (by positivity))
      calc ENNReal.ofReal (a ^ (2 + 2 * r)) = 1 / (ENNReal.ofReal (a ^ (2 + 2 * r)))⁻¹ := by
            rw [one_div, inv_inv]
        _ ≤ _ := ENNReal.div_le_div hnum hden
    · rw [indicator_of_notMem hw]; exact zero_le
  refine le_trans ?_ (lintegral_mono hpt)
  rw [lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball _ _ hρ.le,
    Complex.finrank_real_complex, kerC2]
  have e : a ^ (2 + 2 * r) * ρ ^ 2 = 1 / 16 * a ^ (2 * r) := by
    rw [Real.rpow_add ha, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [ρ]; field_simp; ring
  calc ENNReal.ofReal (1 / 16) * volume (ball (0 : ℂ) 1) * ENNReal.ofReal (a ^ (2 * r))
      = ENNReal.ofReal (a ^ (2 + 2 * r)) * (ENNReal.ofReal (ρ ^ 2) * volume (ball (0 : ℂ) 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e,
          ENNReal.ofReal_mul (by norm_num)]
        ring
    _ ≤ _ := le_rfl

theorem continuous_planeV (V : R3 ≃ₗᵢ[ℝ] R3) : Continuous (planeV V) := by
  unfold planeV; fun_prop

/-- **Plane Part A.** `kerC2 ∫ |etaV V ξ|^{2r} |𝓕 g|² ≤ ∫_ℂ ‖g(· + planeV V w) − g‖₂² / |w|^{2+2r}`. -/
theorem lintegral_rpow_eta_le {r : ℝ} (hr : 0 < r) (V : R3 ≃ₗᵢ[ℝ] R3) {g : R3 → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    kerC2 * ∫⁻ ξ, ENNReal.ofReal (‖etaV V ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ w : ℂ, (∫⁻ x, ‖g (x + planeV V w) - g x‖ₑ ^ (2 : ℝ)) / ‖w‖ₑ ^ (2 + 2 * r) := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hFc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by exact continuous_inner) hgi
  have hE : Continuous fun p : ℂ × R3 => (𝐞 (inner ℝ p.1 (etaV V p.2)) : ℂ) :=
    (Real.continuous_fourierChar.comp
      (continuous_fst.inner ((continuous_etaV V).comp continuous_snd))).subtype_val
  have hm : Measurable fun p : ℂ × R3 =>
      ‖(𝐞 (inner ℝ p.1 (etaV V p.2)) : ℂ) - 1‖ₑ ^ (2 : ℝ) * ‖𝓕 g p.2‖ₑ ^ (2 : ℝ) /
        ‖p.1‖ₑ ^ (2 + 2 * r) :=
    (((hE.sub continuous_const).measurable.eNorm.pow_const _).mul
      ((hFc.comp continuous_snd).measurable.eNorm.pow_const _)).div
      (measurable_fst.eNorm.pow_const _)
  calc kerC2 * ∫⁻ ξ, ENNReal.ofReal (‖etaV V ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)
      = ∫⁻ ξ, kerC2 * ENNReal.ofReal (‖etaV V ξ‖ ^ (2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) := by
        rw [← lintegral_const_mul' _ _ kerC2_ne_top]; simp only [mul_assoc]
    _ ≤ ∫⁻ ξ, (∫⁻ w : ℂ, ‖(𝐞 (inner ℝ w (etaV V ξ)) : ℂ) - 1‖ₑ ^ (2 : ℝ) /
          ‖w‖ₑ ^ (2 + 2 * r)) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) :=
        lintegral_mono fun ξ => by gcongr; exact kernel2_ge hr _
    _ = ∫⁻ ξ, ∫⁻ w : ℂ, ‖(𝐞 (inner ℝ w (etaV V ξ)) : ℂ) - 1‖ₑ ^ (2 : ℝ) *
          ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) / ‖w‖ₑ ^ (2 + 2 * r) := by
        refine lintegral_congr fun ξ => ?_
        rw [← lintegral_mul_const' _ _ (by
          exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
        refine lintegral_congr fun w => ?_
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = ∫⁻ w : ℂ, ∫⁻ ξ, ‖(𝐞 (inner ℝ w (etaV V ξ)) : ℂ) - 1‖ₑ ^ (2 : ℝ) *
          ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) / ‖w‖ₑ ^ (2 + 2 * r) := by
        rw [lintegral_lintegral_swap]
        exact (hm.comp measurable_swap).aemeasurable
    _ = _ := by
        refine lintegral_congr fun w => ?_
        have hmξ : Measurable fun ξ : R3 =>
            ‖(𝐞 (inner ℝ w (etaV V ξ)) : ℂ) - 1‖ₑ ^ (2 : ℝ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) :=
          (((Real.continuous_fourierChar.comp
            (continuous_const.inner (continuous_etaV V))).subtype_val.sub
            continuous_const).measurable.eNorm.pow_const _).mul (hFc.measurable.eNorm.pow_const _)
        rw [lintegral_sub_translate_sq hg hgc (planeV V w)]
        simp only [div_eq_mul_inv, inner_planeV]
        exact lintegral_mul_const _ hmξ

theorem wtF_le (V : R3 ≃ₗᵢ[ℝ] R3) {σ' : ℝ} (h0 : 0 ≤ σ') (h1 : σ' ≤ 1) (ξ : R3) :
    wtF V σ' ξ ≤ 1 + ‖etaV V ξ‖ ^ (2 * σ') := by
  unfold wtF
  have ht : 0 ≤ inner ℝ (V (ev 0)) ξ ^ 2 + inner ℝ (V (ev 1)) ξ ^ 2 := by positivity
  rw [add_assoc]
  calc (1 + (inner ℝ (V (ev 0)) ξ ^ 2 + inner ℝ (V (ev 1)) ξ ^ 2)) ^ σ'
      ≤ 1 ^ σ' + (inner ℝ (V (ev 0)) ξ ^ 2 + inner ℝ (V (ev 1)) ξ ^ 2) ^ σ' :=
        Real.rpow_add_le_add_rpow zero_le_one ht h0 h1
    _ = 1 + ‖etaV V ξ‖ ^ (2 * σ') := by
        rw [Real.one_rpow, ← norm_etaV_sq, Real.rpow_mul (norm_nonneg _)]
        norm_cast

theorem wMassF_sq_eq (V : R3 ≃ₗᵢ[ℝ] R3) (σ' : ℝ) (g : R3 → ℂ) :
    wMassF V σ' g ^ 2 = ∫⁻ ξ, ENNReal.ofReal (wtF V σ' ξ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) := by
  unfold wMassF
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **d1.** For `0 < σ' ≤ 1`:
`wMassF V σ' g² ≤ ‖g‖₂² + kerC2⁻¹ ∫_ℂ ‖g(· + planeV V w) − g‖₂² / |w|^{2+2σ'}`. -/
theorem wMassF_sq_le (V : R3 ≃ₗᵢ[ℝ] R3) {σ' : ℝ} (h0 : 0 < σ') (h1 : σ' ≤ 1) {g : R3 → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    wMassF V σ' g ^ 2 ≤ (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) + kerC2⁻¹ *
      ∫⁻ w : ℂ, (∫⁻ x, ‖g (x + planeV V w) - g x‖ₑ ^ (2 : ℝ)) / ‖w‖ₑ ^ (2 + 2 * σ') := by
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hFc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (by exact continuous_inner) hgi
  have hA := lintegral_rpow_eta_le h0 V hg hgc
  rw [wMassF_sq_eq]
  calc ∫⁻ ξ, ENNReal.ofReal (wtF V σ' ξ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ ξ, (‖𝓕 g ξ‖ₑ ^ (2 : ℝ) +
          ENNReal.ofReal (‖etaV V ξ‖ ^ (2 * σ')) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)) := by
        refine lintegral_mono fun ξ => ?_
        calc ENNReal.ofReal (wtF V σ' ξ) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)
            ≤ ENNReal.ofReal (1 + ‖etaV V ξ‖ ^ (2 * σ')) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) := by
              gcongr; exact wtF_le V h0.le h1 ξ
          _ = _ := by
              rw [ENNReal.ofReal_add zero_le_one (by positivity), add_mul, ENNReal.ofReal_one,
                one_mul]
    _ = (∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)) +
          ∫⁻ ξ, ENNReal.ofReal (‖etaV V ξ‖ ^ (2 * σ')) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) :=
        lintegral_add_left (hFc.measurable.eNorm.pow_const _) _
    _ ≤ _ := by
        rw [UnboundedMagneticLpchiaWeight3D.lintegral_fourier_sq hg hgc]
        gcongr
        calc ∫⁻ ξ, ENNReal.ofReal (‖etaV V ξ‖ ^ (2 * σ')) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)
            = kerC2⁻¹ * (kerC2 * ∫⁻ ξ, ENNReal.ofReal (‖etaV V ξ‖ ^ (2 * σ')) *
                ‖𝓕 g ξ‖ₑ ^ (2 : ℝ)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel kerC2_ne_zero kerC2_ne_top, one_mul]
          _ ≤ _ := by gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticDPlaneGag3D
