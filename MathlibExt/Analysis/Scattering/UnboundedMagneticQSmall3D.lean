/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQSplit3D

/-!
# Unbounded magnetic stability, q step, rung Q6c: a small `A·∇` pairing

The A-part of Step 0, `∫ H (∂ⱼ u) w̄` with `H = A₁ⱼ − A₂ⱼ`, was bounded by
`C ‖H‖_{W^{s,3}} X(u)^½ X(w)^½` (Lemma U1(i)), which does not shrink with `‖H‖₂`. Here:

* `lintegral_lineDeriv_sq_le`: `‖∂_e u‖₂² ≤ 6τ X(u)` for `‖e‖ ≤ 1`, `τ ≥ 1`
  (`|k|² ≤ 2|p_ζ(k)| + 4τ²`).
* `enorm_grad_pair_le_of_bdd`: `|f| ≤ M ⇒ |∫ f (∂_e u) w̄| ≤ √6 M X(u)^½ X(w)^½`.
* `enorm_grad_pair_lpLow_le`: with Bernstein, `|∫ H_{≤N} (∂_e u) w̄| ≤ √6 |B(0,2N)|^½ ‖𝓕H‖₂ X^½X^½`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform Real
open scoped ENNReal SchwartzMap ComplexConjugate LineDeriv

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGONorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `|k|² ≤ 2 |p_ζ(k)| + 4τ²`. -/
theorem norm_sq_le_habSym {τ : ℝ} (hτ : 0 ≤ τ) (F : HabFrame) (k : R3) :
    ‖k‖ ^ 2 ≤ 2 * ‖habSym τ F k‖ + 4 * τ ^ 2 := by
  have hre := abs_re_le_norm_habSym τ F k
  have hi : inner ℝ F.e2 k ≤ ‖k‖ := by
    have := real_inner_le_norm F.e2 k
    rwa [F.norm_e2, one_mul] at this
  have h1 : ‖k‖ ^ 2 - 2 * τ * inner ℝ F.e2 k ≤ ‖habSym τ F k‖ := by
    have := neg_abs_le (-‖k‖ ^ 2 + 2 * τ * inner ℝ F.e2 k); linarith
  have h2 : 2 * τ * inner ℝ F.e2 k ≤ 2 * τ * ‖k‖ := by nlinarith
  nlinarith [sq_nonneg (‖k‖ - 2 * τ)]

/-- **`‖∂_e u‖₂² ≤ 6τ X(u)`** for `‖e‖ ≤ 1` and `τ ≥ 1`. -/
theorem lintegral_lineDeriv_sq_le {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) {e : R3} (he : ‖e‖ ≤ 1)
    (u : 𝓢(R3, ℂ)) :
    ∫⁻ x, ‖(∂_{e} u) x‖ₑ ^ 2 ≤ ENNReal.ofReal (6 * τ) * habX τ F (1 / 2) u := by
  rw [lintegral_enorm_sq_schwartz, habX, habXHat_half,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  have hτ0 : 0 ≤ τ := by linarith
  have hk := norm_sq_le_habSym hτ0 F (freq ξ)
  have hfq : ‖freq ξ‖ = 2 * π * ‖ξ‖ := by
    rw [freq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpt : ‖(𝓕 (∂_{e} u) : 𝓢(R3, ℂ)) ξ‖ ≤ ‖freq ξ‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ := by
    rw [fourier_lineDeriv_apply, norm_mul, norm_mul]
    have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [h2, Complex.norm_real, Real.norm_eq_abs, hfq]
    have hi : |inner ℝ ξ e| ≤ ‖ξ‖ := (abs_real_inner_le_norm ξ e).trans
      (by nlinarith [norm_nonneg ξ])
    have := norm_nonneg ((𝓕 u : 𝓢(R3, ℂ)) ξ)
    have := Real.pi_pos
    calc 2 * π * |inner ℝ ξ e| * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖
        ≤ 2 * π * ‖ξ‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ := by gcongr
      _ = 2 * π * ‖ξ‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ := rfl
  set P := ‖habSym τ F (freq ξ)‖
  have hw : ‖freq ξ‖ ^ 2 ≤ 6 * τ * (P + τ) := by
    have hP : 0 ≤ P := norm_nonneg _
    nlinarith
  rw [show (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) = ENNReal.ofReal (P + τ) by
    rw [ENNReal.ofReal_add (norm_nonneg _) hτ0, ofReal_norm]]
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖(𝓕 (∂_{e} u) : 𝓢(R3, ℂ)) ξ‖ ^ 2 ≤ (‖freq ξ‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hpt 2
    _ = ‖freq ξ‖ ^ 2 * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ ^ 2 := by ring
    _ ≤ 6 * τ * (P + τ) * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **Bounded multiplier against a derivative**: `|f| ≤ M ⇒
|∫ f (∂_e u) w̄| ≤ √6 M X(u)^½ X(w)^½` for `‖e‖ ≤ 1`, `τ ≥ 1`. -/
theorem enorm_grad_pair_le_of_bdd {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) {e : R3} (he : ‖e‖ ≤ 1)
    {f : R3 → ℂ} {M : ℝ≥0∞} (hM : ∀ x, ‖f x‖ₑ ≤ M) (u w : 𝓢(R3, ℂ)) :
    ‖∫ x, f x * (∂_{e} u) x * conj (w x)‖ₑ ≤
      ENNReal.ofReal 6 ^ (1 / 2 : ℝ) * M *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
  set du : 𝓢(R3, ℂ) := ∂_{e} u
  set a := ∫⁻ x, ‖du x‖ₑ ^ 2
  set b := ∫⁻ x, ‖w x‖ₑ ^ 2
  have hum : AEMeasurable (fun x => ‖du x‖ₑ) volume := du.continuous.eNorm.aemeasurable
  have hvm : AEMeasurable (fun x => ‖w x‖ₑ) volume := w.continuous.eNorm.aemeasurable
  have hCS : ∫⁻ x, ‖du x‖ₑ * ‖w x‖ₑ ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hum hvm
    simpa [a, b, ENNReal.rpow_two] using this
  have h1 : ‖∫ x, f x * du x * conj (w x)‖ₑ ≤ M * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    calc ∫⁻ x, ‖f x * du x * conj (w x)‖ₑ ≤ ∫⁻ x, M * (‖du x‖ₑ * ‖w x‖ₑ) := by
          refine lintegral_mono fun x => ?_
          rw [eNorm_mul, eNorm_mul, RCLike.eNorm_conj, mul_assoc]
          gcongr; exact hM x
      _ = M * ∫⁻ x, ‖du x‖ₑ * ‖w x‖ₑ :=
          lintegral_const_mul _ (du.continuous.eNorm.measurable.mul w.continuous.eNorm.measurable)
      _ ≤ _ := by gcongr
  have ha : a ≤ ENNReal.ofReal (6 * τ) * habX τ F (1 / 2) u :=
    lintegral_lineDeriv_sq_le hτ F he u
  have hb : ENNReal.ofReal τ * b ≤ habX τ F (1 / 2) w := by
    rw [show b = _ from lintegral_enorm_sq_schwartz w]
    exact ofReal_mul_lintegral_fourier_sq_le_habX τ F w
  have hab : a * b ≤ ENNReal.ofReal 6 * (habX τ F (1 / 2) u * habX τ F (1 / 2) w) := by
    calc a * b ≤ ENNReal.ofReal (6 * τ) * habX τ F (1 / 2) u * b := by gcongr
      _ = ENNReal.ofReal 6 * habX τ F (1 / 2) u * (ENNReal.ofReal τ * b) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; ring
      _ ≤ ENNReal.ofReal 6 * habX τ F (1 / 2) u * habX τ F (1 / 2) w := by gcongr
      _ = _ := by ring
  calc ‖∫ x, f x * du x * conj (w x)‖ₑ ≤ M * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := h1
    _ = M * (a * b) ^ (1 / 2 : ℝ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ ≤ M * (ENNReal.ofReal 6 * (habX τ F (1 / 2) u * habX τ F (1 / 2) w)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring

/-- **Low part of `H` against a derivative** (Bernstein). -/
theorem enorm_grad_pair_lpLow_le {τ : ℝ} (hτ : 1 ≤ τ) (F : HabFrame) {e : R3} (he : ‖e‖ ≤ 1)
    {N : ℝ} (hN : 0 < N) {H : R3 → ℂ} (hH : Integrable H) (u w : 𝓢(R3, ℂ)) :
    ‖∫ x, lpLow N H x * (∂_{e} u) x * conj (w x)‖ₑ ≤
      ENNReal.ofReal 6 ^ (1 / 2 : ℝ) *
        (volume (Metric.closedBall (0 : R3) (2 * N)) ^ (1 / 2 : ℝ) *
          (∫⁻ ξ, ‖𝓕 H ξ‖ₑ ^ 2) ^ (1 / 2 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) :=
  enorm_grad_pair_le_of_bdd hτ F he (enorm_lpLow_le hN hH) u w

end MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
