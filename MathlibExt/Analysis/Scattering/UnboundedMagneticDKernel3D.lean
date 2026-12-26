/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDPlaneGag3D
public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Split3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseRate3D

/-!
# Piece (d5a): the scalar kernels of piece (d)

* `lintegral_ball_rpow_lt_top`: `∫_{|w| < 1} |w|^{-p} < ∞` on `ℂ` for `p < 2`;
* `lintegral_compl_ball_rpow_lt_top`: `∫_{|w| ≥ 1} |w|^{-p} < ∞` for `p > 2`;
* `norm_fourierChar_sub_one_le`: `|e(θ) − 1| ≤ 2π|θ|`, and `≤ 2`;
* `sq_norm_fourierChar_sub_one_le`: `|e(θ) − 1|² ≤ 4 (2π|θ|)^{2β}` for `0 ≤ β ≤ 1`;
* `h1Bound_mul_le`: `h1Bound(R t)(1 + t^{2(σ'+ε)}) ≤ C (t^{2(σ'+2ε)} + 1)`.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDKernel3D

open MeasureTheory Set Metric Real
open scoped ENNReal FourierTransform
open HabermanLemmaH1

theorem lintegral_ball_rpow_lt_top {p : ℝ} (hp : p < 2) :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-p)) < ⊤ := by
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  by_cases hp0 : p ≤ 0
  · calc ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-p))
        ≤ ∫⁻ _w in ball (0 : ℂ) 1, 1 := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          rw [mem_ball_zero_iff] at hw
          exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one (norm_nonneg _) hw.le (by linarith))
      _ < ⊤ := by simp
  · push Not at hp0
    have hi : IntegrableOn (fun w : ℂ => ‖w‖ ^ (-p)) (ball 0 1) := by
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := p)
        (by rw [hdim]; norm_num) (by rw [hdim]; push_cast; linarith)
        (Filter.Eventually.of_forall fun w => ?_)
        (measurable_norm.pow_const _).aestronglyMeasurable
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    exact hi.lintegral_lt_top

theorem lintegral_compl_ball_rpow_lt_top {p : ℝ} (hp : 2 < p) :
    ∫⁻ w in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (‖w‖ ^ (-p)) < ⊤ := by
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hfin := finite_integral_one_add_norm (μ := (volume : Measure ℂ)) (r := p)
    (by rw [hdim]; push_cast; linarith)
  calc ∫⁻ w in (ball (0 : ℂ) 1)ᶜ, ENNReal.ofReal (‖w‖ ^ (-p))
      ≤ ∫⁻ w, ENNReal.ofReal (2 ^ p) * ENNReal.ofReal ((1 + ‖w‖) ^ (-p)) := by
        refine (setLIntegral_mono' measurableSet_ball.compl fun w hw => ?_).trans
          (setLIntegral_le_lintegral _ _)
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hw
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 < ‖w‖ := by linarith
        have key : (1 + ‖w‖) ^ p ≤ 2 ^ p * ‖w‖ ^ p := by
          rw [← Real.mul_rpow (by norm_num) h1.le]
          exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        rw [Real.rpow_neg h1.le, Real.rpow_neg (by positivity)]
        calc (‖w‖ ^ p)⁻¹ = 2 ^ p * (2 ^ p * ‖w‖ ^ p)⁻¹ := by
              have : (0 : ℝ) < 2 ^ p := by positivity
              have : (0 : ℝ) < ‖w‖ ^ p := Real.rpow_pos_of_pos h1 _
              field_simp
          _ ≤ 2 ^ p * ((1 + ‖w‖) ^ p)⁻¹ := by gcongr
    _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

theorem norm_fourierChar_sub_one_le (θ : ℝ) : ‖(𝐞 θ : ℂ) - 1‖ ≤ 2 * π * |θ| := by
  rw [Real.fourierChar_apply, mul_comm]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * θ)
  simpa [abs_mul, abs_of_pos Real.pi_pos] using this

theorem norm_fourierChar_sub_one_le_two (θ : ℝ) : ‖(𝐞 θ : ℂ) - 1‖ ≤ 2 := by
  calc ‖(𝐞 θ : ℂ) - 1‖ ≤ ‖(𝐞 θ : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [Circle.norm_coe, norm_one]; norm_num

theorem sq_norm_fourierChar_sub_one_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (θ : ℝ) :
    ‖(𝐞 θ : ℂ) - 1‖ ^ 2 ≤ 4 * (2 * π * |θ|) ^ (2 * β) := by
  set x := ‖(𝐞 θ : ℂ) - 1‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx2 : x ≤ 2 := norm_fourierChar_sub_one_le_two θ
  have hxy : x ≤ 2 * π * |θ| := norm_fourierChar_sub_one_le θ
  have e : x ^ 2 = x ^ (2 * (1 - β)) * x ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add' hx0 (by rw [show 2 * (1 - β) + 2 * β = (2 : ℝ) by ring]; norm_num)]
    rw [show 2 * (1 - β) + 2 * β = ((2 : ℕ) : ℝ) by push_cast; ring]
  rw [e]
  have ha : x ^ (2 * (1 - β)) ≤ 4 := by
    calc x ^ (2 * (1 - β)) ≤ 2 ^ (2 * (1 - β)) :=
          Real.rpow_le_rpow hx0 hx2 (by linarith)
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hb : x ^ (2 * β) ≤ (2 * π * |θ|) ^ (2 * β) := Real.rpow_le_rpow hx0 hxy (by linarith)
  exact mul_le_mul ha hb (by positivity) (by norm_num)

theorem rpow_le_one_add_rpow {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hxy : x ≤ y) :
    t ^ x ≤ 1 + t ^ y := by
  rcases le_or_gt t 1 with h | h
  · have := Real.rpow_le_one ht h hx
    linarith [Real.rpow_nonneg ht y]
  · have := Real.rpow_le_rpow_of_exponent_le h.le hxy
    linarith

/-- `h1Bound(R t)(1 + t^{2(σ'+ε)}) ≤ C (t^{2(σ'+2ε)} + 1)` for `t ≥ 0`. -/
theorem h1Bound_mul_le {R σ' ε : ℝ} (hR : 0 ≤ R) (hσ : 0 ≤ σ') (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      h1Bound (R * t) * (1 + t ^ (2 * (σ' + ε))) ≤ C * (t ^ (2 * (σ' + 2 * ε)) + 1) := by
  set A := h1Bound 1
  set B := h1K * (R ^ (2 * ε) / ε)
  have hA : 0 ≤ A := UnboundedMagneticQPhaseRate3D.h1Bound_nonneg' 1
  have hB : 0 ≤ B := mul_nonneg h1K_pos.le (div_nonneg (Real.rpow_nonneg hR _) hε.le)
  refine ⟨4 * (A + B), by positivity, fun t ht => ?_⟩
  have hsplit : h1Bound (R * t) ≤ A + B * t ^ (2 * ε) := by
    have := h1Bound_le_split (Λ := 1) (a := ε) one_pos hε (mul_nonneg hR ht)
    rw [div_one, Real.mul_rpow hR ht] at this
    calc h1Bound (R * t) ≤ A + h1K * (R ^ (2 * ε) * t ^ (2 * ε) / ε) := this
      _ = A + B * t ^ (2 * ε) := by simp only [B]; ring
  have hh0 : 0 ≤ h1Bound (R * t) := UnboundedMagneticQPhaseRate3D.h1Bound_nonneg' _
  set y := 2 * (σ' + 2 * ε)
  have e1 : t ^ (2 * ε) ≤ 1 + t ^ y := rpow_le_one_add_rpow ht (by positivity) (by simp only [y]; linarith)
  have e2 : t ^ (2 * (σ' + ε)) ≤ 1 + t ^ y :=
    rpow_le_one_add_rpow ht (by positivity) (by simp only [y]; linarith)
  have e3 : t ^ (2 * ε) * t ^ (2 * (σ' + ε)) = t ^ y := by
    rw [← Real.rpow_add' ht (by positivity)]; simp only [y]; ring_nf
  have hty : 0 ≤ t ^ y := Real.rpow_nonneg ht _
  have ht1 : 0 ≤ t ^ (2 * ε) := Real.rpow_nonneg ht _
  have ht2 : 0 ≤ t ^ (2 * (σ' + ε)) := Real.rpow_nonneg ht _
  calc h1Bound (R * t) * (1 + t ^ (2 * (σ' + ε)))
      ≤ (A + B * t ^ (2 * ε)) * (1 + t ^ (2 * (σ' + ε))) := by gcongr
    _ = A + A * t ^ (2 * (σ' + ε)) + B * t ^ (2 * ε) + B * (t ^ (2 * ε) * t ^ (2 * (σ' + ε))) := by
        ring
    _ ≤ A * (t ^ y + 1) + A * (1 + t ^ y) + B * (1 + t ^ y) + B * t ^ y := by
        rw [e3]
        have := mul_le_mul_of_nonneg_left e2 hA
        have := mul_le_mul_of_nonneg_left e1 hB
        nlinarith
    _ ≤ 4 * (A + B) * (t ^ y + 1) := by nlinarith

end MathlibExt.Analysis.Scattering.UnboundedMagneticDKernel3D
