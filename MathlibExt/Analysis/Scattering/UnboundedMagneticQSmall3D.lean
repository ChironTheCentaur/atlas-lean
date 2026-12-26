/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQSplit3D
public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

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

/-! ### The high part `H − H_{≤N}` in `L³` -/

/-- Mean-one kernels: `|A(x) − (k ∗ A)(x)| ≤ W(k)^{2/3} (∫ |A(x−y) − A(x)|³ / |y|^{3+3s})^{1/3}`. -/
theorem enorm_sub_conv_le_of_mean_one {s : ℝ} (hs : -1 < s) {k A : R3 → ℂ} (hk : Integrable k)
    (hk1 : ∫ y, k y = 1) (hA : AEStronglyMeasurable A volume) (x : R3)
    (hI : Integrable (fun y => k y * A (x - y))) :
    ‖A x - ∫ y, k y * A (x - y)‖ₑ ≤ kerW s k ^ (2 / 3 : ℝ) *
      (∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) / ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := by
  have heq : A x - ∫ y, k y * A (x - y) = -∫ y, k y * (A (x - y) - A x) := by
    have h2 : Integrable (fun y => k y * A x) := hk.mul_const _
    simp_rw [mul_sub]
    rw [integral_sub hI h2, integral_mul_const, hk1, one_mul]; ring
  rw [heq, eNorm_neg]
  have hAx : AEMeasurable (fun y => A (x - y)) volume :=
    (hA.comp_measurePreserving ((volume : Measure R3).measurePreserving_sub_left x)).aemeasurable
  have hy0 : ∀ᵐ y ∂(volume : Measure R3), y ≠ 0 := by
    have : (volume : Measure R3) {0} = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.1 this
  calc ‖∫ y, k y * (A (x - y) - A x)‖ₑ
      ≤ ∫⁻ y, ‖k y * (A (x - y) - A x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, (‖k y‖ₑ * ‖y‖ₑ ^ (1 + s)) * (‖A (x - y) - A x‖ₑ / ‖y‖ₑ ^ (1 + s)) := by
        refine lintegral_congr_ae (hy0.mono fun y hy => ?_)
        have h1 : ‖y‖ₑ ^ (1 + s) ≠ 0 := by
          have : ‖y‖ₑ ≠ 0 := by simpa using hy
          exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 this) eNorm_ne_top).ne'
        have h2 : ‖y‖ₑ ^ (1 + s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) eNorm_ne_top
        simp only []
        rw [eNorm_mul, mul_assoc, ENNReal.mul_div_cancel h1 h2]
    _ ≤ (∫⁻ y, (‖k y‖ₑ * ‖y‖ₑ ^ (1 + s)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) *
        (∫⁻ y, (‖A (x - y) - A x‖ₑ / ‖y‖ₑ ^ (1 + s)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
        refine ENNReal.lintegral_mul_le_Lp_mul_Lq _ ⟨by norm_num, by norm_num, by norm_num⟩ ?_ ?_
        · exact hk.aestronglyMeasurable.eNorm.mul (by fun_prop)
        · exact ((hAx.sub aemeasurable_const).eNorm).div (by fun_prop)
    _ = _ := by
        congr 1
        · rw [show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num, kerW]
          congr 2; funext y
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          congr 2; ring
        · congr 2; funext y
          rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          congr 2; ring

open FourierTransform in
/-- The low-pass kernel has mean one. -/
theorem integral_lpKer {N : ℝ} (hN : 0 < N) : ∫ y, lpKer N y = 1 := by
  simp only [lpKer, kerDil]
  rw [integral_const_mul]
  have h := integral_comp_smul_three hN (𝓕⁻ (lpBump : R3 → ℂ))
  rw [h, integral_fourierInv_schwartz, lpBump_apply, bumpF_eq_one (by simp), Complex.real_smul,
    mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]

open FourierTransform in
/-- `y ↦ lpKer N y · H(x − y)` is integrable for every `x` (bounded kernel, `H ∈ L¹`). -/
theorem integrable_lpKer_mul {N : ℝ} (hN : 0 < N) {H : R3 → ℂ} (hH : Integrable H) (x : R3) :
    Integrable (fun y => lpKer N y * H (x - y)) := by
  set f : 𝓢(R3, ℂ) := 𝓕⁻ lpBump
  have hf : ∀ y, (𝓕⁻ (lpBump : R3 → ℂ)) y = f y := fun y => by
    rw [← SchwartzMap.fourierInv_coe]
  refine (hH.comp_sub_left x).bdd_mul (c := N ^ 3 * SchwartzMap.seminorm ℝ 0 0 f)
    (integrable_lpKer hN).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  simp only [lpKer, kerDil, hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
    (0 : ℝ) ≤ N ^ 3)]
  gcongr
  exact SchwartzMap.norm_le_seminorm ℝ f _

/-- **High part in `L³`**: `‖H − H_{≤N}‖₃ ≤ W(𝓕⁻ b)^{2/3} N^{-s} D_s(H)^{1/3}`. -/
theorem eLpNorm_sub_lpLow_le {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) (hN : 0 < N) {H : R3 → ℂ}
    (hH : Integrable H) :
    eLpNorm (fun x => H x - lpLow N H x) 3 volume ≤
      kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
        slobD s H ^ (1 / 3 : ℝ) := by
  set k := lpKer N
  have hk := integrable_lpKer hN
  have hW : kerW s (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
  have hWN : kerW s k ≠ ⊤ := by
    simp only [k, lpKer]; rw [kerW_kerDil hs0 hN]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.ne
  have hconv : (fun x => H x - lpLow N H x) = fun x => H x - ∫ y, k y * H (x - y) :=
    funext fun x => by rw [lpLow_eq_conv hN hH]
  have hmeas : AEStronglyMeasurable (fun x => H x - ∫ y, k y * H (x - y)) volume :=
    hH.aestronglyMeasurable.sub (aestronglyMeasurable_conv hk.aestronglyMeasurable
      hH.aestronglyMeasurable)
  have hpt := fun x => enorm_sub_conv_le_of_mean_one hs0 hk (integral_lpKer hN)
    hH.aestronglyMeasurable x (integrable_lpKer_mul hN hH x)
  have hmain : eLpNorm (fun x => H x - ∫ y, k y * H (x - y)) 3 volume ≤
      kerW s k ^ (2 / 3 : ℝ) * slobD s H ^ (1 / 3 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [show (3 : ℝ≥0∞).toReal = 3 by norm_num]
    calc (∫⁻ x, ‖H x - ∫ y, k y * H (x - y)‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
        ≤ (∫⁻ x, kerW s k ^ (2 : ℝ) *
            ∫⁻ y, ‖H (x - y) - H x‖ₑ ^ (3 : ℝ) / ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := by
          gcongr with x
          calc ‖H x - ∫ y, k y * H (x - y)‖ₑ ^ (3 : ℝ)
              ≤ (kerW s k ^ (2 / 3 : ℝ) * (∫⁻ y, ‖H (x - y) - H x‖ₑ ^ (3 : ℝ) /
                  ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
                ENNReal.rpow_le_rpow (hpt x) (by norm_num)
            _ = _ := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                  ← ENNReal.rpow_mul]
                norm_num
      _ = (kerW s k ^ (2 : ℝ) * slobD s H) ^ (1 / 3 : ℝ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hWN),
            lintegral_shift_slob]
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  rw [hconv]
  refine hmain.trans (le_of_eq ?_)
  simp only [k, lpKer]
  rw [kerW_kerDil hs0 hN, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hN.le,
    show (-(3 * s) / 2 * (2 / 3) : ℝ) = -s by ring, mul_comm (ENNReal.ofReal _)]

/-! ### Interpolation of the Slobodeckij integral -/

/-- The far kernel `1_{|z| ≥ δ} |z|^{-(3+3s)}`. -/
def farK (s δ : ℝ) (z : R3) : ℝ≥0∞ :=
  {z : R3 | δ ≤ ‖z‖}.indicator (fun z => (‖z‖ₑ ^ (3 + 3 * s))⁻¹) z

theorem measurable_farK (s δ : ℝ) : Measurable (farK s δ) :=
  (measurable_eNorm.pow_const _).inv.indicator (measurableSet_le measurable_const measurable_norm)

/-- `∫_{|z| ≥ δ} |z|^{-(3+3s)} dz = 4π δ^{-3s} / (3s)`. -/
theorem lintegral_farK {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∫⁻ z, farK s δ z = ENNReal.ofReal (4 * π * (δ ^ (-(3 * s)) / (3 * s))) := by
  rw [lintegral_eq_sphere_radial _ (measurable_farK s δ)]
  have ha : -1 - 3 * s < -1 := by linarith
  have hint := integrableOn_Ioi_rpow_of_lt ha hδ
  have hval : ∫ t in Ioi δ, t ^ (-1 - 3 * s) = δ ^ (-(3 * s)) / (3 * s) := by
    rw [integral_Ioi_rpow_of_lt ha hδ, show -1 - 3 * s + 1 = -(3 * s) by ring]; field_simp
  have hinner : ∀ ω : Metric.sphere (0 : R3) 1,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * farK s δ (t • (ω : R3)) =
        ENNReal.ofReal (δ ^ (-(3 * s)) / (3 * s)) := by
    intro ω
    have hω : ‖(ω : R3)‖ = 1 := by simp
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * farK s δ (t • (ω : R3)) =
        (Ici δ).indicator (fun t => ENNReal.ofReal (t ^ (-1 - 3 * s))) t := by
      intro t ht
      have ht : (0 : ℝ) < t := ht
      have hn : ‖t • (ω : R3)‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht.le]
      have hne : ‖t • (ω : R3)‖ₑ = ENNReal.ofReal t := by rw [← ofReal_norm, hn]
      by_cases hdt : δ ≤ t
      · rw [farK, indicator_of_mem (show t • (ω : R3) ∈ {z : R3 | δ ≤ ‖z‖} by
          simp only [mem_ofPred_eq, hn]; exact hdt), indicator_of_mem (show t ∈ Ici δ from hdt),
          hne, ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_add ht]
        congr 1; push_cast; ring
      · rw [farK, indicator_of_notMem (show t • (ω : R3) ∉ {z : R3 | δ ≤ ‖z‖} by
          simp only [mem_ofPred_eq, hn]; exact hdt),
          indicator_of_notMem (show t ∉ Ici δ from hdt), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      show Ici δ ∩ Ioi (0 : ℝ) = Ici δ from inter_eq_left.2 fun t (ht : δ ≤ t) => hδ.trans_le ht,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      ← ofReal_integral_eq_lintegral_ofReal hint, hval]
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : δ < t) =>
      Real.rpow_nonneg (hδ.trans ht).le _
  simp_rw [hinner]
  rw [lintegral_const, sph_univ, ← ENNReal.ofReal_mul (by positivity), mul_comm]

theorem farK_neg (s δ : ℝ) (z : R3) : farK s δ (-z) = farK s δ z := by
  simp only [farK, indicator_apply, mem_ofPred_eq, norm_neg, eNorm_neg]

/-- Pointwise interpolation of the Slobodeckij integrand. -/
theorem slob_integrand_le {s s₂ δ : ℝ} (hs : 0 < s) (hss : s ≤ s₂) (hδ : 0 < δ) (a b : ℂ)
    (x y : R3) :
    ‖a - b‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s) ≤
      ENNReal.ofReal (δ ^ (3 * (s₂ - s))) * (‖a - b‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s₂)) +
        4 * (‖a‖ₑ ^ (3 : ℝ) + ‖b‖ₑ ^ (3 : ℝ)) * farK s δ (x - y) := by
  set r := ‖x - y‖ₑ
  by_cases hxy : x = y
  · subst hxy
    by_cases hab : a - b = 0
    · rw [hab, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_div]; exact bot_le
    · -- `‖x - x‖ = 0 < δ`, the near case with `r = 0` gives `⊤` on both sides
      have hr : r = 0 := by simp [r]
      have h1 : r ^ (3 + 3 * s₂) = 0 := by rw [hr]; exact ENNReal.zero_rpow_of_pos (by linarith)
      have hne : ‖a - b‖ₑ ^ (3 : ℝ) ≠ 0 := by
        have : ‖a - b‖ₑ ≠ 0 := by simpa using hab
        exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 this) eNorm_ne_top).ne'
      have hd : ENNReal.ofReal (δ ^ (3 * (s₂ - s))) ≠ 0 := by
        rw [ENNReal.ofReal_ne_zero_iff]; exact Real.rpow_pos_of_pos hδ _
      rw [h1, ENNReal.div_zero hne, ENNReal.mul_top hd]
      exact le_top.trans le_self_add
  have hr0 : r ≠ 0 := by simpa [r, sub_eq_zero] using hxy
  have hrt : r ≠ ⊤ := eNorm_ne_top
  by_cases hnear : ‖x - y‖ < δ
  · refine le_trans ?_ le_self_add
    have hsplit : r ^ (3 + 3 * s₂) = r ^ (3 + 3 * s) * r ^ (3 * (s₂ - s)) := by
      rw [← ENNReal.rpow_add _ _ hr0 hrt]; congr 1; ring
    have hrd : r ^ (3 * (s₂ - s)) ≤ ENNReal.ofReal (δ ^ (3 * (s₂ - s))) := by
      rw [← ENNReal.ofReal_rpow_of_pos hδ]
      refine ENNReal.rpow_le_rpow ?_ (by linarith)
      rw [show r = ENNReal.ofReal ‖x - y‖ from (ofReal_norm _).symm]
      exact ENNReal.ofReal_le_ofReal hnear.le
    have hp0 : r ^ (3 + 3 * s) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hr0) hrt).ne'
    have hpt : r ^ (3 + 3 * s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hrt
    have hq0 : r ^ (3 * (s₂ - s)) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hr0) hrt).ne'
    have hqt : r ^ (3 * (s₂ - s)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hrt
    calc ‖a - b‖ₑ ^ (3 : ℝ) / r ^ (3 + 3 * s)
        = r ^ (3 * (s₂ - s)) * (‖a - b‖ₑ ^ (3 : ℝ) / r ^ (3 + 3 * s₂)) := by
          rw [hsplit, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hp0) (Or.inl hpt)]
          rw [show r ^ (3 * (s₂ - s)) * ((r ^ (3 + 3 * s))⁻¹ * (r ^ (3 * (s₂ - s)))⁻¹ *
              ‖a - b‖ₑ ^ (3 : ℝ)) = (r ^ (3 + 3 * s))⁻¹ * ‖a - b‖ₑ ^ (3 : ℝ) *
              (r ^ (3 * (s₂ - s)) * (r ^ (3 * (s₂ - s)))⁻¹) by ring,
            ENNReal.mul_inv_cancel hq0 hqt, mul_one]
      _ ≤ _ := by gcongr
  · refine le_trans ?_ le_add_self
    have hfar : farK s δ (x - y) = (r ^ (3 + 3 * s))⁻¹ := by
      rw [farK, indicator_of_mem (show x - y ∈ {z : R3 | δ ≤ ‖z‖} from not_lt.1 hnear)]
    rw [hfar, ENNReal.div_eq_inv_mul, mul_comm]
    gcongr
    calc ‖a - b‖ₑ ^ (3 : ℝ) ≤ (‖a‖ₑ + ‖b‖ₑ) ^ (3 : ℝ) := by
          gcongr; exact eNorm_sub_le
      _ ≤ (2 : ℝ≥0∞) ^ ((3 : ℝ) - 1) * (‖a‖ₑ ^ (3 : ℝ) + ‖b‖ₑ ^ (3 : ℝ)) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
      _ = _ := by
          congr 1
          rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]; norm_num

/-- **Interpolation**: `D_s(g) ≤ δ^{3(s₂−s)} D_{s₂}(g) + 8 (4π δ^{-3s}/(3s)) ‖g‖₃³`. -/
theorem slobD_le_interp {s s₂ δ : ℝ} (hs : 0 < s) (hss : s ≤ s₂) (hδ : 0 < δ) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    slobD s g ≤ ENNReal.ofReal (δ ^ (3 * (s₂ - s))) * slobD s₂ g +
      8 * ENNReal.ofReal (4 * π * (δ ^ (-(3 * s)) / (3 * s))) * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) := by
  set c := ENNReal.ofReal (δ ^ (3 * (s₂ - s)))
  set G : R3 → ℝ≥0∞ := fun x => ‖g x‖ₑ ^ (3 : ℝ)
  set K := farK s δ
  set IK := ∫⁻ z, K z
  have hG : AEMeasurable G volume := hg.aemeasurable.eNorm.pow_const _
  have hK : Measurable K := measurable_farK s δ
  have hKx : ∀ x : R3, Measurable fun y : R3 => K (x - y) :=
    fun x => hK.comp (measurable_const.sub measurable_id)
  have hIK : ∀ x : R3, ∫⁻ y, K (x - y) = IK := fun x =>
    lintegral_sub_left_eq_self (fun z => K z) x
  have hIK' : ∀ y : R3, ∫⁻ x, K (x - y) = IK := fun y =>
    lintegral_sub_right_eq_self (fun z => K z) y
  -- pointwise
  have h1 : slobD s g ≤ ∫⁻ x, ∫⁻ y, (c * (‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s₂)) +
      4 * (G x + G y) * K (x - y)) := by
    unfold slobD
    exact lintegral_mono fun x => lintegral_mono fun y =>
      slob_integrand_le hs hss hδ (g x) (g y) x y
  -- the far part
  have hfar : ∀ x, ∫⁻ y, 4 * (G x + G y) * K (x - y) =
      4 * (G x * IK + ∫⁻ y, G y * K (x - y)) := by
    intro x
    calc ∫⁻ y, 4 * (G x + G y) * K (x - y) = ∫⁻ y, 4 * (G x * K (x - y) + G y * K (x - y)) := by
          simp_rw [mul_assoc, add_mul]
      _ = 4 * ∫⁻ y, (G x * K (x - y) + G y * K (x - y)) := lintegral_const_mul' _ _ (by norm_num)
      _ = _ := by
          rw [lintegral_add_left' ((hKx x).aemeasurable.const_mul _), lintegral_const_mul _ (hKx x),
            hIK]
  have hprod : AEMeasurable (Function.uncurry fun (x y : R3) => G y * K (x - y))
      ((volume : Measure R3).prod volume) :=
    hG.comp_snd.mul (hK.comp (measurable_fst.sub measurable_snd)).aemeasurable
  have hconv : ∫⁻ x, ∫⁻ y, G y * K (x - y) = (∫⁻ y, G y) * IK := by
    rw [lintegral_lintegral_swap hprod]
    calc ∫⁻ y, ∫⁻ x, G y * K (x - y) = ∫⁻ y, G y * IK := lintegral_congr fun y => by
          rw [lintegral_const_mul _ (show Measurable fun x : R3 => K (x - y) from
            hK.comp (measurable_id.sub measurable_const)), hIK']
      _ = _ := lintegral_mul_const'' _ hG
  have hIKv : IK = ENNReal.ofReal (4 * π * (δ ^ (-(3 * s)) / (3 * s))) := lintegral_farK hs hδ
  have hfarm : ∀ x : R3, AEMeasurable (fun y => 4 * (G x + G y) * K (x - y)) volume := fun x =>
    ((aemeasurable_const.add hG).const_mul 4).mul (hKx x).aemeasurable
  have hFm : AEMeasurable (fun x => 4 * (G x * IK + ∫⁻ y, G y * K (x - y))) volume :=
    ((hG.mul_const IK).add hprod.lintegral_prod_right').const_mul 4
  calc slobD s g ≤ _ := h1
    _ = ∫⁻ x, (c * ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s₂)) +
          4 * (G x * IK + ∫⁻ y, G y * K (x - y)) := lintegral_congr fun x => by
        rw [lintegral_add_right' _ (hfarm x), lintegral_const_mul' c _ ENNReal.ofReal_ne_top,
          hfar]
    _ = c * slobD s₂ g + 4 * ((∫⁻ x, G x) * IK + (∫⁻ y, G y) * IK) := by
        rw [lintegral_add_right' _ hFm, lintegral_const_mul' c _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_left' (hG.mul_const IK), lintegral_mul_const'' _ hG, hconv]
        rfl
    _ = _ := by rw [hIKv]; ring

/-! ### The Slobodeckij integral of a convolution -/

/-- `(∫ |k| D)³ ≤ (∫ |k|)² ∫ |k| D³` (Hölder with exponents `3/2, 3`). -/
theorem lintegral_mul_cube_le {k D : R3 → ℝ≥0∞} (hk : AEMeasurable k volume)
    (hD : AEMeasurable D volume) :
    (∫⁻ z, k z * D z) ^ (3 : ℝ) ≤ (∫⁻ z, k z) ^ (2 : ℝ) * ∫⁻ z, k z * D z ^ (3 : ℝ) := by
  have hf : AEMeasurable (fun z => k z ^ (2 / 3 : ℝ)) volume := hk.pow_const _
  have hg : AEMeasurable (fun z => k z ^ (1 / 3 : ℝ) * D z) volume :=
    (hk.pow_const _).mul hD
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate (3 / 2) 3) hf hg
  have hsplit : ∀ z, k z * D z = k z ^ (2 / 3 : ℝ) * (k z ^ (1 / 3 : ℝ) * D z) := fun z => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have h1 : ∀ z, (k z ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = k z := fun z => by
    rw [← ENNReal.rpow_mul]; norm_num
  have h2 : ∀ z, (k z ^ (1 / 3 : ℝ) * D z) ^ (3 : ℝ) = k z * D z ^ (3 : ℝ) := fun z => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  have hH' : ∫⁻ z, k z * D z ≤
      (∫⁻ z, k z) ^ (1 / (3 / 2) : ℝ) * (∫⁻ z, k z * D z ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
    calc ∫⁻ z, k z * D z = ∫⁻ z, k z ^ (2 / 3 : ℝ) * (k z ^ (1 / 3 : ℝ) * D z) :=
          lintegral_congr fun z => hsplit z
      _ ≤ _ := hH
      _ = _ := by
          congr 2
          · exact lintegral_congr fun z => h1 z
          · exact lintegral_congr fun z => h2 z
  calc (∫⁻ z, k z * D z) ^ (3 : ℝ)
      ≤ ((∫⁻ z, k z) ^ (1 / (3 / 2) : ℝ) * (∫⁻ z, k z * D z ^ (3 : ℝ)) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
        ENNReal.rpow_le_rpow hH' (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

/-- **Convolution**: `D_s(k ∗ A) ≤ ‖k‖₁³ D_s(A)` for measurable `k, A` with `k A(x − ·)`
integrable for every `x`. -/
theorem slobD_conv_le (s : ℝ) {k A : R3 → ℂ} (hk : Measurable k) (hki : Integrable k)
    (hA : Measurable A) (hI : ∀ x, Integrable (fun z => k z * A (x - z))) :
    slobD s (fun x => ∫ z, k z * A (x - z)) ≤ (∫⁻ z, ‖k z‖ₑ) ^ (3 : ℝ) * slobD s A := by
  set Kn := ∫⁻ z, ‖k z‖ₑ
  set p := 3 + 3 * s
  -- pointwise
  have hpt : ∀ x y, ‖(∫ z, k z * A (x - z)) - ∫ z, k z * A (y - z)‖ₑ ^ (3 : ℝ) ≤
      Kn ^ (2 : ℝ) * ∫⁻ z, ‖k z‖ₑ * ‖A (x - z) - A (y - z)‖ₑ ^ (3 : ℝ) := by
    intro x y
    rw [← integral_sub (hI x) (hI y)]
    have hle : ‖∫ z, (k z * A (x - z) - k z * A (y - z))‖ₑ ≤
        ∫⁻ z, ‖k z‖ₑ * ‖A (x - z) - A (y - z)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      congr 1; funext z; rw [← mul_sub, eNorm_mul]
    refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans ?_
    exact lintegral_mul_cube_le hk.eNorm.aemeasurable
      ((hA.comp (measurable_const.sub measurable_id)).sub
        (hA.comp (measurable_const.sub measurable_id))).eNorm.aemeasurable
  have hF : ∀ x, Measurable fun q : R3 × R3 =>
      ‖k q.1‖ₑ * ‖A (x - q.1) - A (q.2 - q.1)‖ₑ ^ (3 : ℝ) / ‖x - q.2‖ₑ ^ p := fun x => by
    fun_prop
  have hKn : Kn ≠ ⊤ := hki.2.ne
  have hK2 : Kn ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hKn
  have hG : ∀ x y, Measurable fun z : R3 => ‖k z‖ₑ * ‖A (x - z) - A (y - z)‖ₑ ^ (3 : ℝ) :=
    fun x y => by fun_prop
  have h3 : Measurable fun q : (R3 × R3) × R3 =>
      ‖k q.1.2‖ₑ * ‖A (q.1.1 - q.1.2) - A (q.2 - q.1.2)‖ₑ ^ (3 : ℝ) / ‖q.1.1 - q.2‖ₑ ^ p := by
    fun_prop
  calc slobD s (fun x => ∫ z, k z * A (x - z))
      ≤ ∫⁻ x, ∫⁻ y, Kn ^ (2 : ℝ) *
          (∫⁻ z, ‖k z‖ₑ * ‖A (x - z) - A (y - z)‖ₑ ^ (3 : ℝ)) / ‖x - y‖ₑ ^ p := by
        unfold slobD
        exact lintegral_mono fun x => lintegral_mono fun y => by gcongr; exact hpt x y
    _ = Kn ^ (2 : ℝ) * ∫⁻ x, ∫⁻ z, ∫⁻ y,
          ‖k z‖ₑ * ‖A (x - z) - A (y - z)‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ p := by
        rw [← lintegral_const_mul' _ _ hK2]
        refine lintegral_congr fun x => ?_
        rw [lintegral_lintegral_swap (hF x).aemeasurable, ← lintegral_const_mul' _ _ hK2]
        refine lintegral_congr fun y => ?_
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const _ (hG x y), mul_assoc]
    _ = Kn ^ (2 : ℝ) * ∫⁻ z, ‖k z‖ₑ * slobD s A := by
        congr 1
        rw [lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun z => ?_
        simp_rw [mul_div_assoc]
        rw [show (fun x => ∫⁻ y, ‖k z‖ₑ * (‖A (x - z) - A (y - z)‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ p)) =
            fun x => ‖k z‖ₑ * ∫⁻ y, ‖A (x - z) - A (y - z)‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ p from
          funext fun x => lintegral_const_mul' _ _ eNorm_ne_top,
          lintegral_const_mul' _ _ eNorm_ne_top]
        congr 1
        have htr : ∀ x : R3, ∫⁻ y, ‖A (x - z) - A (y - z)‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ p =
            ∫⁻ y, ‖A (x - z) - A y‖ₑ ^ (3 : ℝ) / ‖(x - z) - y‖ₑ ^ p := by
          intro x
          rw [← lintegral_sub_right_eq_self
            (fun y => ‖A (x - z) - A y‖ₑ ^ (3 : ℝ) / ‖(x - z) - y‖ₑ ^ p) z]
          congr 1; funext y; rw [sub_sub_sub_cancel_right]
        simp_rw [htr]
        unfold slobD
        exact lintegral_sub_right_eq_self
          (fun x => ∫⁻ y, ‖A x - A y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ p) z
    _ = _ := by
        rw [lintegral_mul_const _ hk.eNorm, ← mul_assoc]
        congr 1
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, ENNReal.rpow_natCast]
        ring

/-! ### The Slobodeckij integral of the high part -/

/-- `D_s(f − h) ≤ 4 (D_s f + D_s h)`. -/
theorem slobD_sub_le (s : ℝ) {f h : R3 → ℂ} (hf : Measurable f) :
    slobD s (fun x => f x - h x) ≤ 4 * (slobD s f + slobD s h) := by
  have hpt : ∀ x y, ‖(f x - h x) - (f y - h y)‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s) ≤
      4 * (‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s) +
        ‖h x - h y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) := by
    intro x y
    rw [← ENNReal.add_div, ← mul_div_assoc]
    gcongr
    calc ‖(f x - h x) - (f y - h y)‖ₑ ^ (3 : ℝ) ≤ (‖f x - f y‖ₑ + ‖h x - h y‖ₑ) ^ (3 : ℝ) := by
          gcongr
          rw [show (f x - h x) - (f y - h y) = (f x - f y) - (h x - h y) by ring]
          exact eNorm_sub_le
      _ ≤ (2 : ℝ≥0∞) ^ ((3 : ℝ) - 1) * (‖f x - f y‖ₑ ^ (3 : ℝ) + ‖h x - h y‖ₑ ^ (3 : ℝ)) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by norm_num)
      _ = _ := by
          congr 1
          rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]; norm_num
  have hm : ∀ x, Measurable fun y : R3 => ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s) :=
    fun x => by fun_prop
  have hm2 : Measurable fun x : R3 => ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s) := by
    have : Measurable fun q : R3 × R3 => ‖f q.1 - f q.2‖ₑ ^ (3 : ℝ) / ‖q.1 - q.2‖ₑ ^ (3 + 3 * s) :=
      by fun_prop
    exact this.lintegral_prod_right'
  unfold slobD
  calc ∫⁻ x, ∫⁻ y, ‖(f x - h x) - (f y - h y)‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)
      ≤ ∫⁻ x, 4 * ((∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) +
          ∫⁻ y, ‖h x - h y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) := by
        refine lintegral_mono fun x => ?_
        rw [← lintegral_add_left (hm x), ← lintegral_const_mul' _ _ (by norm_num)]
        exact lintegral_mono fun y => hpt x y
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hm2]

theorem measurable_lpKer (N : ℝ) : Measurable (lpKer N) := by
  have hc : Continuous (𝓕⁻ (lpBump : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ lpBump : 𝓢(R3, ℂ)).continuous
  exact (continuous_const.mul (hc.comp (continuous_const_smul N))).measurable

/-- `D_s(H_{≤N}) ≤ ‖𝓕⁻ b‖₁³ D_s(H)`. -/
theorem slobD_lpLow_le (s : ℝ) {N : ℝ} (hN : 0 < N) {H : R3 → ℂ} (hH : Integrable H)
    (hHm : Measurable H) :
    slobD s (lpLow N H) ≤ (∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ) ^ (3 : ℝ) * slobD s H := by
  rw [show lpLow N H = fun x => ∫ z, lpKer N z * H (x - z) from funext (lpLow_eq_conv hN hH),
    ← lintegral_lpKer hN]
  exact slobD_conv_le s (measurable_lpKer N) (integrable_lpKer hN) hHm
    (integrable_lpKer_mul hN hH)

theorem lintegral_cube_eq {g : R3 → ℂ} (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) = eLpNorm g 3 volume ^ (3 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg,
    show ((3 : ℝ≥0∞)).toReal = 3 by norm_num]
  exact lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num)

/-- The constant in the high-part Slobodeckij bound. -/
def highConst (s s₂ : ℝ) : ℝ≥0∞ :=
  4 * (1 + (∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ) ^ (3 : ℝ)) +
    8 * ENNReal.ofReal (4 * π / (3 * s)) *
      (kerW s₂ (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)) ^ (3 : ℝ)

theorem highConst_ne_top {s s₂ : ℝ} (hs₂0 : 0 ≤ s₂) (hs₂ : s₂ ≤ 1) : highConst s s₂ ≠ ⊤ := by
  have hW : kerW s₂ (𝓕⁻ (lpBump : R3 → ℂ)) ≠ ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]; exact (kerW_lt_top (by linarith) hs₂ _).ne
  unfold highConst
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2
    ⟨by norm_num, ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      lintegral_fourierInv_lpBump_lt_top.ne⟩), ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (by norm_num) ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW))⟩

/-- **High part, Slobodeckij integral**: for `N ≥ 1` and `0 < s ≤ s₂ ≤ 1`,
`D_s(H − H_{≤N}) ≤ N^{-3(s₂−s)} · c · D_{s₂}(H)`. -/
theorem slobD_high_le {s s₂ N : ℝ} (hs : 0 < s) (hss : s ≤ s₂) (hs₂ : s₂ ≤ 1) (hN : 1 ≤ N)
    {H : R3 → ℂ} (hH : Integrable H) (hHm : Measurable H) :
    slobD s (fun x => H x - lpLow N H x) ≤
      ENNReal.ofReal (N ^ (-(3 * (s₂ - s)))) * (highConst s s₂ * slobD s₂ H) := by
  have hN0 : 0 < N := by linarith
  set g := fun x => H x - lpLow N H x
  set D := slobD s₂ H
  set Kb := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ
  set W := kerW s₂ (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hgm : AEStronglyMeasurable g volume :=
    hH.1.sub (continuous_lpLow hN0 hH).aestronglyMeasurable
  have hi := slobD_le_interp hs hss (inv_pos.2 hN0) hgm
  have hD2 : slobD s₂ g ≤ 4 * (1 + Kb ^ (3 : ℝ)) * D := by
    calc slobD s₂ g ≤ 4 * (D + slobD s₂ (lpLow N H)) := slobD_sub_le s₂ (h := lpLow N H) hHm
      _ ≤ 4 * (D + Kb ^ (3 : ℝ) * D) := by gcongr; exact slobD_lpLow_le s₂ hN0 hH hHm
      _ = _ := by ring
  have hL3 : ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) ≤ (W * ENNReal.ofReal (N ^ (-s₂))) ^ (3 : ℝ) * D := by
    rw [lintegral_cube_eq hgm]
    calc eLpNorm g 3 volume ^ (3 : ℝ) ≤ (W * ENNReal.ofReal (N ^ (-s₂)) * D ^ (1 / 3 : ℝ)) ^
          (3 : ℝ) := by
          gcongr; exact eLpNorm_sub_lpLow_le (by linarith) hs₂ hN0 hH
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  have e1 : ENNReal.ofReal (N⁻¹ ^ (3 * (s₂ - s))) = ENNReal.ofReal (N ^ (-(3 * (s₂ - s)))) := by
    rw [Real.inv_rpow hN0.le, Real.rpow_neg hN0.le]
  have e2 : ENNReal.ofReal (4 * π * (N⁻¹ ^ (-(3 * s)) / (3 * s))) *
      (ENNReal.ofReal (N ^ (-s₂))) ^ (3 : ℝ) =
      ENNReal.ofReal (N ^ (-(3 * (s₂ - s)))) * ENNReal.ofReal (4 * π / (3 * s)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_mul hN0.le, Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le]
    have : N ^ (-(-(3 * s))) * N ^ (-s₂ * 3) = N ^ (-(3 * (s₂ - s))) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [← this]; field_simp
  calc slobD s g ≤ ENNReal.ofReal (N⁻¹ ^ (3 * (s₂ - s))) * slobD s₂ g +
        8 * ENNReal.ofReal (4 * π * (N⁻¹ ^ (-(3 * s)) / (3 * s))) *
          ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) := hi
    _ ≤ ENNReal.ofReal (N⁻¹ ^ (3 * (s₂ - s))) * (4 * (1 + Kb ^ (3 : ℝ)) * D) +
        8 * ENNReal.ofReal (4 * π * (N⁻¹ ^ (-(3 * s)) / (3 * s))) *
          ((W * ENNReal.ofReal (N ^ (-s₂))) ^ (3 : ℝ) * D) := by gcongr
    _ = _ := by
        rw [e1, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        unfold highConst
        rw [show 8 * ENNReal.ofReal (4 * π * (N⁻¹ ^ (-(3 * s)) / (3 * s))) *
            (W ^ (3 : ℝ) * ENNReal.ofReal (N ^ (-s₂)) ^ (3 : ℝ) * D) =
            8 * (ENNReal.ofReal (4 * π * (N⁻¹ ^ (-(3 * s)) / (3 * s))) *
              ENNReal.ofReal (N ^ (-s₂)) ^ (3 : ℝ)) * W ^ (3 : ℝ) * D by ring, e2]
        ring

/-- **High part of the gradient pairing** (Lemma U1 on `H − H_{≤N}`): for `N ≥ 1` and
`s ≤ s₂ ≤ 1`, `|∫ (H − H_{≤N}) ∂_e u conj w| ≤ C N^{-(s₂−s)} D_{s₂}(H)^{1/3} X(u)^½ X(w)^½`. -/
theorem habU1_grad_high {a s s₂ : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hss : s ≤ s₂) (hs₂ : s₂ ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 1 ≤ N →
      ∀ {H : R3 → ℂ}, Integrable H → Measurable H → slobD s₂ H ≠ ⊤ → ∀ (u w : 𝓢(R3, ℂ)),
      ‖∫ x, (H x - lpLow N H x) * (∂_{e} u) x * conj (w x)‖ₑ ≤
        C * ENNReal.ofReal (N ^ (-(s₂ - s))) * slobD s₂ H ^ (1 / 3 : ℝ) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := hss.trans hs₂
  obtain ⟨C, hC, hU⟩ := habU1_grad ha14 ha3 h1 h2 hs1 e
  set W := kerW s₂ (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hW : W ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [← SchwartzMap.fourierInv_coe]; exact (kerW_lt_top (by linarith) hs₂ _).ne
  set M := highConst s s₂ ^ (1 / 3 : ℝ)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (highConst_ne_top (by linarith) hs₂)
  refine ⟨C * (W + M), ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨hW, hM⟩), ?_⟩
  intro τ hτ F N hN H hH hHm hD u w
  have hN0 : 0 < N := by linarith
  set g := fun x => H x - lpLow N H x
  set D3 := slobD s₂ H ^ (1 / 3 : ℝ)
  set r := ENNReal.ofReal (N ^ (-(s₂ - s)))
  have hgm : AEStronglyMeasurable g volume :=
    hH.1.sub (continuous_lpLow hN0 hH).aestronglyMeasurable
  have hgi : Integrable g := hH.sub (integrable_lpLow hN0 hH)
  -- L³ part
  have hL : eLpNorm g 3 volume ≤ W * r * D3 := by
    calc eLpNorm g 3 volume ≤ W * ENNReal.ofReal (N ^ (-s₂)) * D3 :=
          eLpNorm_sub_lpLow_le (by linarith) hs₂ hN0 hH
      _ ≤ W * r * D3 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hN ?_)) (by positivity))
            (by positivity)
          linarith
  -- Slobodeckij part
  have hS : slobD s g ^ (1 / 3 : ℝ) ≤ M * r * D3 := by
    calc slobD s g ^ (1 / 3 : ℝ) ≤
          (ENNReal.ofReal (N ^ (-(3 * (s₂ - s)))) * (highConst s s₂ * slobD s₂ H)) ^
            (1 / 3 : ℝ) := by
          gcongr; exact slobD_high_le hs0 hss hs₂ hN hH hHm
      _ = M * r * D3 := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.rpow_mul hN0.le]
          have : -(3 * (s₂ - s)) * (1 / 3) = -(s₂ - s) := by ring
          rw [this]; ring
  have hD3 : D3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hgL : MemLp g 3 volume :=
    have hlt : eLpNorm g 3 volume < ⊤ := hL.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top hW.lt_top ENNReal.ofReal_lt_top) hD3.lt_top)
    hlt
  have hgD : slobD s g ≠ ⊤ := by
    have := hS.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hM.lt_top
      ENNReal.ofReal_lt_top) hD3.lt_top)
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at this
    exact lt_irrefl _ this
  calc ‖∫ x, g x * (∂_{e} u) x * conj (w x)‖ₑ ≤
        C * (eLpNorm g 3 volume + slobD s g ^ (1 / 3 : ℝ)) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) :=
        hU hτ F hgi hgL hgD u w
    _ ≤ C * (W * r * D3 + M * r * D3) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticQSmall3D
