/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobLink3D
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The embedding `W^{s,3}(ℝ³) ⊂ L^p`, `3 ≤ p < 3 + 3s` (for A1's representation of `A²`)

For `0 < s < 1` and `3 ≤ p < 3 + 3s`: one `C < ∞` with `‖f‖_{L^p} ≤ C ‖f‖_{W^{s,3}}` for every
measurable `f` (`eLpNorm_le_slobNorm`). Not the sharp range `p < 3/(1−s)`, but it reaches
`α = 2 − 6/p` up to `2s/(1+s) > s`, which is what the `A²` representation needs.

Route (dyadic ball averages, reusing MS3b `UnboundedMagneticSliceSobolev3D`):
`‖f(y)‖ ≤ ∑ₖ bₖ(y)` (`enorm_le_tsum_dyPiece`), with the sup bound `bₖ³ ≤ Sₖ ~ rₖ⁻³‖f‖₃³` and the
`L³` bound `∫ bₖ³ ≲ rₖ^{3s} [f]³`; then `bₖ^p ≤ Sₖ^{(p−3)/3} bₖ³`, weighted Hölder on `ℕ` and a
geometric series (`p < 3 + 3s`). Measurable `f`: mollify, Fatou.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticEmbedLp3D

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Convolution
open ContinuousLinearMap (lsmul lsmul_apply)
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Weighted Hölder on `ℕ`, exponent `p > 1`.** -/
theorem tsum_rpow_le {p : ℝ} (hp : 1 < p) (b h : ℕ → ℝ≥0∞) (hh : ∀ k, h k ≠ 0)
    (hh' : ∀ k, h k ≠ ⊤) :
    (∑' k, b k) ^ p ≤ (∑' k, h k ^ (p / (p - 1))) ^ (p - 1) * ∑' k, (b k * (h k)⁻¹) ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    rw [inv_div]; field_simp; ring
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ) hpq
    (f := fun k => b k * (h k)⁻¹) (g := h) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable
  simp only [lintegral_count] at H
  have e : ∀ k, b k * (h k)⁻¹ * h k = b k := fun k => by
    rw [mul_assoc, ENNReal.inv_mul_cancel (hh k) (hh' k), mul_one]
  simp only [Pi.mul_apply, e] at H
  calc (∑' k, b k) ^ p ≤ ((∑' k, (b k * (h k)⁻¹) ^ p) ^ (1 / p) *
        (∑' k, h k ^ (p / (p - 1))) ^ (1 / (p / (p - 1)))) ^ p :=
        ENNReal.rpow_le_rpow H hp0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_comm]
        have := hp1.ne'
        have := hp0.ne'
        congr 2
        · field_simp
        · simp [inv_mul_cancel₀ this]

theorem ballInd_eq_indicator (r : ℝ) (a y : 𝔼) :
    ballInd r a y = (closedBall a r).indicator 1 y := by
  by_cases h : dist a y ≤ r
  · rw [ballInd_of_le h, indicator_of_mem (by rw [mem_closedBall, dist_comm]; exact h),
      Pi.one_apply]
  · rw [ballInd_of_not_le h, indicator_of_notMem (by rw [mem_closedBall, dist_comm]; exact h)]

theorem lintegral_ballInd (r : ℝ) (a : 𝔼) :
    ∫⁻ y, ballInd r a y = volume (closedBall (0 : 𝔼) r) := by
  simp_rw [ballInd_eq_indicator]
  rw [lintegral_indicator_one measurableSet_closedBall, volume_closedBall_center]

theorem lintegral_ballInd_mul_ballInd_le (r : ℝ) (a b : 𝔼) :
    ∫⁻ y, ballInd r a y * ballInd r b y ≤ volume (closedBall (0 : 𝔼) r) * ballInd (2 * r) a b := by
  by_cases hab : dist a b ≤ 2 * r
  · rw [ballInd_of_le hab, mul_one, ← lintegral_ballInd r a]
    exact lintegral_mono fun y => by
      calc _ ≤ ballInd r a y * 1 := mul_le_mul' le_rfl (ballInd_le_one _ _ _)
        _ = _ := mul_one _
  · have h0 : ∀ y, ballInd r a y * ballInd r b y = 0 := by
      intro y
      by_cases ha : dist a y ≤ r
      · have hb : ¬ dist b y ≤ r := by
          intro hb; apply hab
          calc dist a b ≤ dist a y + dist b y := dist_triangle_right _ _ _
            _ ≤ 2 * r := by linarith
        rw [ballInd_of_not_le hb, mul_zero]
      · rw [ballInd_of_not_le ha, zero_mul]
    simp only [h0, lintegral_zero]
    exact zero_le

/-- **E3 (integration of the step functional over `ℝ³`).** -/
theorem lintegral_stepFun_le {f : 𝔼 → ℂ} (hf : Continuous f) (r : ℝ) :
    ∫⁻ y, stepFun f r y ≤ volume (closedBall (0 : 𝔼) r) *
      ∫⁻ a, ∫⁻ b, ballInd (2 * r) a b * ‖f a - f b‖ₑ ^ (3 : ℝ) := by
  have hH : Measurable (fun q : (𝔼 × 𝔼) × 𝔼 => ballInd r q.1.2 q.1.1 * ballInd r q.2 q.1.1 *
      ‖f q.1.2 - f q.2‖ₑ ^ (3 : ℝ)) :=
    ((Measurable.ballInd' r (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_fst)).mul
      (Measurable.ballInd' r measurable_snd (measurable_fst.comp measurable_fst))).mul
      (Measurable.enormSubRpow hf (measurable_snd.comp measurable_fst) measurable_snd)
  unfold stepFun
  rw [lintegral_lintegral_swap (hH.lintegral_prod_right').aemeasurable]
  have hc : volume (closedBall (0 : 𝔼) r) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun a => ?_
  have hHa : Measurable (fun q : 𝔼 × 𝔼 => ballInd r a q.1 * ballInd r q.2 q.1 *
      ‖f a - f q.2‖ₑ ^ (3 : ℝ)) :=
    hH.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hHa.aemeasurable, ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun b => ?_
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top),
    ← mul_assoc]
  exact mul_le_mul' (lintegral_ballInd_mul_ballInd_le r a b) le_rfl

theorem lintegral_stepFun_le_kernel {f : 𝔼 → ℂ} (hf : Continuous f) {σ r : ℝ} (hσ : 0 ≤ σ)
    (hr : 0 ≤ r) :
    ∫⁻ y, stepFun f r y ≤ volume (closedBall (0 : 𝔼) r) *
      (ENNReal.ofReal ((2 * r) ^ (3 + 3 * σ)) * slobD σ f) := by
  refine (lintegral_stepFun_le hf r).trans (mul_le_mul' le_rfl ?_)
  rw [slobD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => ballInd_mul_le_kernel (by linarith) (by linarith) a b _ ?_
  intro hab; subst hab; simp

theorem lintegral_baseFun {f : 𝔼 → ℂ} (hf : Continuous f) :
    ∫⁻ y, baseFun f y = volume (closedBall (0 : 𝔼) 1) * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ) := by
  have hH : Measurable (fun q : 𝔼 × 𝔼 => ballInd 1 q.2 q.1 * ‖f q.2‖ₑ ^ (3 : ℝ)) :=
    (Measurable.ballInd' 1 measurable_snd measurable_fst).mul
      ((hf.measurable.comp measurable_snd).eNorm.pow_const _)
  unfold baseFun
  rw [lintegral_lintegral_swap hH.aemeasurable, ← lintegral_const_mul' _ _
    measure_closedBall_lt_top.ne]
  refine lintegral_congr fun a => ?_
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top),
    lintegral_ballInd]

/-! ### Sup bounds and the `p`-th power of the pieces -/

/-- `F = ∫ ‖f‖³`. -/
abbrev embF (f : 𝔼 → ℂ) : ℝ≥0∞ := ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)

/-- The sup level of the `k`-th piece. -/
def supS (f : 𝔼 → ℂ) (k : ℕ) : ℝ≥0∞ := 8 * (volume (closedBall (0 : 𝔼) (dyR k)))⁻¹ * embF f

theorem enorm_ballAvg_rpow_le_F {f : 𝔼 → ℂ} (hf : Continuous f) {r : ℝ} (hr : 0 < r) (y : 𝔼) :
    ‖ballAvg f r y‖ₑ ^ (3 : ℝ) ≤ (volume (closedBall (0 : 𝔼) r))⁻¹ * embF f := by
  refine (enorm_ballAvg_rpow_le hf hr y).trans ?_
  rw [volume_closedBall_center]
  exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

theorem le_rpow_third {x T : ℝ≥0∞} (h : x ^ (3 : ℝ) ≤ T) : x ≤ T ^ (1 / 3 : ℝ) := by
  calc x = (x ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)

theorem dyPiece_rpow_le_supS {f : 𝔼 → ℂ} (hf : Continuous f) (y : 𝔼) (k : ℕ) :
    dyPiece f y k ^ (3 : ℝ) ≤ supS f k := by
  cases k with
  | zero =>
    refine (enorm_ballAvg_rpow_le_F hf (dyR_pos 0) y).trans ?_
    rw [supS, mul_assoc]
    exact le_mul_of_one_le_left' (by norm_num)
  | succ k =>
    set T := (volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ * embF f
    have hu : ‖ballAvg f (dyR k) y‖ₑ ^ (3 : ℝ) ≤ T := by
      refine (enorm_ballAvg_rpow_le_F hf (dyR_pos k) y).trans (mul_le_mul' ?_ le_rfl)
      exact ENNReal.inv_le_inv.2 (measure_mono (closedBall_subset_closedBall (dyR_succ_le k)))
    have hv := enorm_ballAvg_rpow_le_F hf (dyR_pos (k + 1)) y
    have h2 : dyPiece f y (k + 1) ≤ 2 * T ^ (1 / 3 : ℝ) := by
      calc dyPiece f y (k + 1) ≤ ‖ballAvg f (dyR k) y‖ₑ + ‖ballAvg f (dyR (k + 1)) y‖ₑ :=
            eNorm_sub_le
        _ ≤ T ^ (1 / 3 : ℝ) + T ^ (1 / 3 : ℝ) := add_le_add (le_rpow_third hu) (le_rpow_third hv)
        _ = _ := (two_mul _).symm
    calc dyPiece f y (k + 1) ^ (3 : ℝ) ≤ (2 * T ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
          ENNReal.rpow_le_rpow h2 (by norm_num)
      _ = 8 * T := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num
      _ = supS f (k + 1) := by rw [supS, mul_assoc]

theorem dyPiece_rpow_p_le {f : 𝔼 → ℂ} (hf : Continuous f) {p : ℝ} (hp : 3 ≤ p) (y : 𝔼)
    (k : ℕ) : dyPiece f y k ^ p ≤ supS f k ^ ((p - 3) / 3) * dyG f k y := by
  have ha : 0 ≤ (p - 3) / 3 := div_nonneg (by linarith) (by norm_num)
  calc dyPiece f y k ^ p = (dyPiece f y k ^ (3 : ℝ)) ^ ((p - 3) / 3) * dyPiece f y k ^ (3 : ℝ) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by norm_num)]
        congr 1; ring
    _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (dyPiece_rpow_le_supS hf y k) ha)
        (dyPiece_rpow_le hf y k)

/-- **Pointwise `p`-bound.** -/
theorem enorm_rpow_p_le {f : 𝔼 → ℂ} (hf : Continuous f) {p : ℝ} (hp : 3 ≤ p) (α : ℝ) (y : 𝔼) :
    ‖f y‖ₑ ^ p ≤ (∑' k, dyW α k ^ (p / (p - 1))) ^ (p - 1) *
      ∑' k, (dyW α k)⁻¹ ^ p * supS f k ^ ((p - 3) / 3) * dyG f k y := by
  have hp0 : 0 ≤ p := by linarith
  calc ‖f y‖ₑ ^ p ≤ (∑' k, dyPiece f y k) ^ p :=
        ENNReal.rpow_le_rpow (enorm_le_tsum_dyPiece hf y) hp0
    _ ≤ _ := tsum_rpow_le (by linarith) _ _ (dyW_ne_zero α) (dyW_ne_top α)
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (tsum_le_tsum fun k => ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, mul_comm (dyPiece f y k ^ p), mul_assoc]
        exact mul_le_mul' le_rfl (dyPiece_rpow_p_le hf hp y k)

/-! ### Integrals of the pieces -/

theorem V1_ne_zero : volume (closedBall (0 : 𝔼) 1) ≠ 0 :=
  (measure_closedBall_pos _ _ one_pos).ne'

theorem V1_ne_top : volume (closedBall (0 : 𝔼) 1) ≠ ⊤ := measure_closedBall_lt_top.ne

theorem lintegral_dyG_zero {f : 𝔼 → ℂ} (hf : Continuous f) : ∫⁻ y, dyG f 0 y = embF f := by
  change ∫⁻ y, (volume (closedBall (0 : 𝔼) 1))⁻¹ * baseFun f y = _
  rw [lintegral_const_mul _ (measurable_baseFun hf), lintegral_baseFun hf, ← mul_assoc,
    ENNReal.inv_mul_cancel V1_ne_zero V1_ne_top, one_mul]

theorem lintegral_dyG_succ_le {f : 𝔼 → ℂ} (hf : Continuous f) {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) :
    ∫⁻ y, dyG f (k + 1) y ≤ (volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ *
      (ENNReal.ofReal ((2 * dyR k) ^ (3 + 3 * σ)) * slobD σ f) := by
  change ∫⁻ y, (volume (closedBall (0 : 𝔼) (dyR k)) *
      volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ * stepFun f (dyR k) y ≤ _
  have hV0 := (volume_closedBall_pos (dyR_pos k) (0 : 𝔼)).ne'
  have hVt := volume_closedBall_ne_top (dyR k) (0 : 𝔼)
  rw [lintegral_const_mul _ (measurable_stepFun hf _)]
  calc _ ≤ (volume (closedBall (0 : 𝔼) (dyR k)) * volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ *
        (volume (closedBall (0 : 𝔼) (dyR k)) *
          (ENNReal.ofReal ((2 * dyR k) ^ (3 + 3 * σ)) * slobD σ f)) :=
        mul_le_mul' le_rfl (lintegral_stepFun_le_kernel hf hσ (dyR_pos k).le)
    _ = _ := by
        rw [ENNReal.mul_inv (Or.inl hV0) (Or.inl hVt), mul_comm (volume (closedBall (0 : 𝔼)
          (dyR k)))⁻¹, mul_assoc, ← mul_assoc (volume (closedBall (0 : 𝔼) (dyR k)))⁻¹,
          ENNReal.inv_mul_cancel hV0 hVt, one_mul]

/-! ### The constants -/

theorem dyW_weight_ne_top' {α q r : ℝ} (hα : 0 < α) (hq : 0 < q) (hr : 0 ≤ r) :
    (∑' k, dyW α k ^ q) ^ r ≠ ⊤ := by
  refine ENNReal.rpow_ne_top_of_nonneg hr ?_
  have e : ∀ k, dyW α k ^ q = ENNReal.ofReal (1 * ((1 / 2 : ℝ) ^ (α * q)) ^ k) := by
    intro k
    rw [dyW, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (dyR_pos k).le _) hq.le,
      ← Real.rpow_mul (dyR_pos k).le, dyR_rpow, one_mul]
  simp_rw [e]
  exact tsum_ofReal_geom_ne_top zero_le_one (by positivity) (half_rpow_lt_one (by positivity))

theorem invVol_eq {r : ℝ} (hr : 0 < r) : (volume (closedBall (0 : 𝔼) r))⁻¹ =
    ENNReal.ofReal ((r ^ 3)⁻¹) * (volume (closedBall (0 : 𝔼) 1))⁻¹ := by
  have h0 : ENNReal.ofReal (r ^ 3) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [volume_closedBall_E r hr.le, ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos (by positivity)]

theorem embR_eq {α p σ ρ : ℝ} (hρ : 0 < ρ) :
    ((ρ ^ α)⁻¹) ^ p * ((ρ ^ 3)⁻¹) ^ ((p - 3) / 3) * ((ρ ^ 3)⁻¹ * (2 * (2 * ρ)) ^ (3 + 3 * σ)) =
      (2 * 2 : ℝ) ^ (3 + 3 * σ) * ρ ^ (3 + 3 * σ - p - α * p) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hA : 0 < ρ ^ α := Real.rpow_pos_of_pos hρ α
  have h3 : 0 < ρ ^ 3 := pow_pos hρ 3
  have L1 : Real.log (((ρ ^ α)⁻¹) ^ p) = p * -(α * Real.log ρ) := by
    rw [Real.log_rpow (inv_pos.2 hA), Real.log_inv, Real.log_rpow hρ]
  have L2 : Real.log (((ρ ^ 3)⁻¹) ^ ((p - 3) / 3)) = (p - 3) / 3 * -(3 * Real.log ρ) := by
    rw [Real.log_rpow (inv_pos.2 h3), Real.log_inv, Real.log_pow]; push_cast; ring
  have L3 : Real.log ((ρ ^ 3)⁻¹) = -(3 * Real.log ρ) := by
    rw [Real.log_inv, Real.log_pow]; push_cast; ring
  have L4 : Real.log ((2 * (2 * ρ)) ^ (3 + 3 * σ)) =
      (3 + 3 * σ) * (Real.log 2 + (Real.log 2 + Real.log ρ)) := by
    rw [Real.log_rpow (by positivity), Real.log_mul h2.ne' (by positivity),
      Real.log_mul h2.ne' hρ.ne']
  have L5 : Real.log ((2 * 2 : ℝ) ^ (3 + 3 * σ)) = (3 + 3 * σ) * (Real.log 2 + Real.log 2) := by
    rw [Real.log_rpow (by positivity), Real.log_mul h2.ne' h2.ne']
  have L6 : Real.log (ρ ^ (3 + 3 * σ - p - α * p)) = (3 + 3 * σ - p - α * p) * Real.log ρ :=
    Real.log_rpow hρ _
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    L1, L2, L3, L4, L5, L6]
  ring

/-- The step constants. -/
def embB (α p σ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  (dyW α (k + 1))⁻¹ ^ p * (8 * (volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹) ^ ((p - 3) / 3) *
    ((volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ * ENNReal.ofReal ((2 * dyR k) ^ (3 + 3 * σ)))

theorem embB_eq {α p σ : ℝ} (hp : 3 ≤ p) (k : ℕ) : embB α p σ k =
    8 ^ ((p - 3) / 3) * (volume (closedBall (0 : 𝔼) 1))⁻¹ ^ ((p - 3) / 3) *
      (volume (closedBall (0 : 𝔼) 1))⁻¹ *
        ENNReal.ofReal ((2 * 2 : ℝ) ^ (3 + 3 * σ) * dyR (k + 1) ^ (3 + 3 * σ - p - α * p)) := by
  have ha : 0 ≤ (p - 3) / 3 := div_nonneg (by linarith) (by norm_num)
  have hρ := dyR_pos (k + 1)
  have hk : dyR k = 2 * dyR (k + 1) := by simp only [dyR, pow_succ]; ring
  have hA : 0 < dyR (k + 1) ^ α := Real.rpow_pos_of_pos hρ α
  have h3 : 0 < dyR (k + 1) ^ 3 := pow_pos hρ 3
  rw [embB, dyW, hk, invVol_eq hρ, ← ENNReal.ofReal_inv_of_pos hA,
    ENNReal.ofReal_rpow_of_nonneg (inv_pos.2 hA).le (by linarith),
    ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ ha,
    ENNReal.ofReal_rpow_of_nonneg (inv_pos.2 h3).le ha, ← embR_eq hρ,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  ring

theorem tsum_embB_ne_top {α p σ : ℝ} (hp : 3 ≤ p) (he : 0 < 3 + 3 * σ - p - α * p) :
    ∑' k, embB α p σ k ≠ ⊤ := by
  have ha : 0 ≤ (p - 3) / 3 := div_nonneg (by linarith) (by norm_num)
  set e := 3 + 3 * σ - p - α * p
  have hterm : ∀ k, embB α p σ k = 8 ^ ((p - 3) / 3) *
      (volume (closedBall (0 : 𝔼) 1))⁻¹ ^ ((p - 3) / 3) * (volume (closedBall (0 : 𝔼) 1))⁻¹ *
        ENNReal.ofReal (((2 * 2 : ℝ) ^ (3 + 3 * σ) * (1 / 2 : ℝ) ^ e) *
          ((1 / 2 : ℝ) ^ e) ^ k) := by
    intro k
    rw [embB_eq hp, dyR_rpow, pow_succ]
    congr 2; ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]
  have hV := ENNReal.inv_ne_top.2 V1_ne_zero
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha (by norm_num)) (ENNReal.rpow_ne_top_of_nonneg ha hV)) hV)
    (tsum_ofReal_geom_ne_top (by positivity) (by positivity) (half_rpow_lt_one he))

/-! ### The continuous case -/

theorem tsum_split (g : ℕ → ℝ≥0∞) : ∑' k, g k = g 0 + ∑' k, g (k + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

/-- **E4 (continuous `f`).** -/
theorem lintegral_rpow_le_of_continuous {s p : ℝ} (hs : 0 < s) (hp : 3 ≤ p)
    (hps : p < 3 + 3 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝔼 → ℂ, Continuous f →
      ∫⁻ y, ‖f y‖ₑ ^ p ≤ C * (embF f ^ ((p - 3) / 3) * (embF f + slobD s f)) := by
  set a := (p - 3) / 3
  have ha : 0 ≤ a := div_nonneg (by linarith) (by norm_num)
  set α := (3 + 3 * s - p) / (2 * p)
  have hp0 : 0 < p := by linarith
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have he : 0 < 3 + 3 * s - p - α * p := by
    have : α * p = (3 + 3 * s - p) / 2 := by simp only [α]; field_simp
    rw [this]; linarith
  set W := (∑' k, dyW α k ^ (p / (p - 1))) ^ (p - 1)
  have hW : W ≠ ⊤ := dyW_weight_ne_top' hα (div_pos hp0 (by linarith)) (by linarith)
  set A0 := (dyW α 0)⁻¹ ^ p * (8 * (volume (closedBall (0 : 𝔼) (dyR 0)))⁻¹) ^ a
  have hA0 : A0 ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.inv_ne_top.2 (dyW_ne_zero _ _)))
    (ENNReal.rpow_ne_top_of_nonneg ha (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.inv_ne_top.2 (volume_closedBall_pos (dyR_pos 0) 0).ne')))
  set B := ∑' k, embB α p s k
  have hB : B ≠ ⊤ := tsum_embB_ne_top hp he
  refine ⟨W * (A0 + B), ENNReal.mul_ne_top hW (ENNReal.add_ne_top.2 ⟨hA0, hB⟩), fun f hf => ?_⟩
  calc ∫⁻ y, ‖f y‖ₑ ^ p ≤ ∫⁻ y, W * ∑' k, (dyW α k)⁻¹ ^ p * supS f k ^ a * dyG f k y :=
        lintegral_mono fun y => enorm_rpow_p_le hf hp α y
    _ = W * ∑' k, (dyW α k)⁻¹ ^ p * supS f k ^ a * ∫⁻ y, dyG f k y := by
        rw [lintegral_const_mul' _ _ hW,
          lintegral_tsum fun k => ((measurable_dyG hf k).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun k => lintegral_const_mul _ (measurable_dyG hf k)
    _ = W * ((dyW α 0)⁻¹ ^ p * supS f 0 ^ a * embF f + ∑' k, (dyW α (k + 1))⁻¹ ^ p *
          supS f (k + 1) ^ a * ∫⁻ y, dyG f (k + 1) y) := by
        rw [tsum_split (fun k => (dyW α k)⁻¹ ^ p * supS f k ^ a * ∫⁻ y, dyG f k y),
          lintegral_dyG_zero hf]
    _ ≤ W * (A0 * (embF f ^ a * embF f) + B * (embF f ^ a * slobD s f)) := by
        refine mul_le_mul' le_rfl (add_le_add (le_of_eq ?_) ?_)
        · rw [supS, ENNReal.mul_rpow_of_nonneg _ _ ha]; ring
        · rw [← ENNReal.tsum_mul_right]
          refine tsum_le_tsum fun k => ?_
          calc _ ≤ (dyW α (k + 1))⁻¹ ^ p * supS f (k + 1) ^ a *
                ((volume (closedBall (0 : 𝔼) (dyR (k + 1))))⁻¹ *
                  (ENNReal.ofReal ((2 * dyR k) ^ (3 + 3 * s)) * slobD s f)) :=
                mul_le_mul' le_rfl (lintegral_dyG_succ_le hf hs.le k)
            _ = _ := by rw [supS, ENNReal.mul_rpow_of_nonneg _ _ ha, embB]; ring
    _ ≤ W * (A0 * (embF f ^ a * (embF f + slobD s f)) +
          B * (embF f ^ a * (embF f + slobD s f))) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by rw [← add_mul, mul_assoc]

/-- **E5 (continuous `f`, Slobodeckij form).** -/
theorem lintegral_rpow_le_slobNorm_of_continuous {s p : ℝ} (hs : 0 < s) (hp : 3 ≤ p)
    (hps : p < 3 + 3 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝔼 → ℂ, Continuous f →
      ∫⁻ y, ‖f y‖ₑ ^ p ≤ C * slobNorm s f ^ p := by
  obtain ⟨C, hC, hb⟩ := lintegral_rpow_le_of_continuous hs hp hps
  refine ⟨C * 2, ENNReal.mul_ne_top hC (by norm_num), fun f hf => ?_⟩
  set X := slobNorm s f
  have ha : 0 ≤ (p - 3) / 3 := div_nonneg (by linarith) (by norm_num)
  have hF : embF f ≤ X ^ (3 : ℝ) := lintegral_rpow_le_slobNorm s hf.aestronglyMeasurable
  have hD : slobD s f ≤ X ^ (3 : ℝ) := slobD_le_slobNorm s f
  have e : (X ^ (3 : ℝ)) ^ ((p - 3) / 3) * X ^ (3 : ℝ) = X ^ p := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
    congr 1; ring
  calc _ ≤ C * (embF f ^ ((p - 3) / 3) * (embF f + slobD s f)) := hb f hf
    _ ≤ C * ((X ^ (3 : ℝ)) ^ ((p - 3) / 3) * (X ^ (3 : ℝ) + X ^ (3 : ℝ))) :=
        mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hF ha) (add_le_add hF hD))
    _ = C * 2 * X ^ p := by
        rw [← two_mul, mul_left_comm ((X ^ (3 : ℝ)) ^ ((p - 3) / 3)), e, mul_assoc]

/-! ### Mollification -/

/-- A shrinking family of bumps. -/
def bumpN (n : ℕ) : ContDiffBump (0 : 𝔼) where
  rIn := 1 / ((n : ℝ) + 2)
  rOut := 2 / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

/-- The mollifier, as a complex kernel. -/
def kerN (n : ℕ) (z : 𝔼) : ℂ := ((bumpN n).normed volume z : ℂ)

theorem measurable_kerN (n : ℕ) : Measurable (kerN n) :=
  (Complex.continuous_ofReal.comp (bumpN n).continuous_normed).measurable

theorem lintegral_enorm_kerN (n : ℕ) : ∫⁻ z, ‖kerN n z‖ₑ = 1 := by
  have e : ∀ z, ‖kerN n z‖ₑ = ENNReal.ofReal ((bumpN n).normed volume z) := fun z => by
    rw [kerN, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ((bumpN n).nonneg_normed z)]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (bumpN n).integrable_normed
    (Filter.Eventually.of_forall fun z => (bumpN n).nonneg_normed z), (bumpN n).integral_normed,
    ENNReal.ofReal_one]

theorem convK_kerN_eq (n : ℕ) (f : 𝔼 → ℂ) :
    convK (kerN n) f = ((bumpN n).normed volume ⋆[lsmul ℝ ℝ, volume] f) := by
  funext x
  rw [convK, convolution_def]
  congr 1

theorem continuous_convK_kerN (n : ℕ) {f : 𝔼 → ℂ} (hf : LocallyIntegrable f volume) :
    Continuous (convK (kerN n) f) := by
  rw [convK_kerN_eq]
  exact (bumpN n).hasCompactSupport_normed.continuous_convolution_left _
    (bumpN n).continuous_normed hf

theorem integrable_kerN_mul (n : ℕ) {f : 𝔼 → ℂ} (hf : LocallyIntegrable f volume) (a : 𝔼) :
    Integrable (fun z => kerN n z * f (a - z)) := by
  have h := ((bumpN n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (lsmul ℝ ℝ) ((bumpN n).continuous_normed (μ := volume)) hf a
  refine Integrable.congr h (Filter.Eventually.of_forall fun t => ?_)
  change lsmul ℝ ℝ ((bumpN n).normed volume t) (f (a - t)) = _
  rw [lsmul_apply, Complex.real_smul]; rfl

theorem slobNorm_convK_kerN_le (s : ℝ) (n : ℕ) {f : 𝔼 → ℂ} (hfm : Measurable f)
    (hf : LocallyIntegrable f volume) : slobNorm s (convK (kerN n) f) ≤ slobNorm s f := by
  have hc := continuous_convK_kerN n hf
  have hL : eLpNorm (convK (kerN n) f) 3 volume ≤ eLpNorm f 3 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hc.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hfm.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have h := lintegral_convK_rpow_le (measurable_kerN n) hfm
    rw [lintegral_enorm_kerN, ENNReal.one_rpow, one_mul] at h
    simpa using h
  have hD : slobD s (convK (kerN n) f) ≤ slobD s f := by
    have h := slobD_convK_le (measurable_kerN n) hfm s (integrable_kerN_mul n hf)
    rwa [lintegral_enorm_kerN, ENNReal.one_rpow, one_mul] at h
  rw [slobNorm_eq, slobNorm_eq]
  exact add_le_add hL (ENNReal.rpow_le_rpow hD (by norm_num))

theorem tendsto_rOut_bumpN : Tendsto (fun n => (bumpN n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 2 / ((n : ℝ) + 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem ae_tendsto_convK_kerN {f : 𝔼 → ℂ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => convK (kerN n) f x) atTop (𝓝 (f x)) := by
  have hr : ∀ᶠ n in atTop, (bumpN n).rOut ≤ 2 * (bumpN n).rIn :=
    Filter.Eventually.of_forall fun n => by
      change 2 / ((n : ℝ) + 2) ≤ 2 * (1 / ((n : ℝ) + 2))
      rw [mul_one_div]
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    tendsto_rOut_bumpN hr hf] with x hx
  rw [show (fun n => convK (kerN n) f x) =
    fun n => ((bumpN n).normed volume ⋆[lsmul ℝ ℝ, volume] f) x from
      funext fun n => by rw [convK_kerN_eq]]
  exact hx

/-! ### The measurable case -/

/-- **E6 (measurable `f`).** -/
theorem lintegral_rpow_le_slobNorm' {s p : ℝ} (hs : 0 < s) (hp : 3 ≤ p) (hps : p < 3 + 3 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝔼 → ℂ, Measurable f →
      ∫⁻ y, ‖f y‖ₑ ^ p ≤ C * slobNorm s f ^ p := by
  obtain ⟨C, hC, hb⟩ := lintegral_rpow_le_slobNorm_of_continuous hs hp hps
  have hp0 : 0 < p := by linarith
  refine ⟨C + 1, ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩, fun f hf => ?_⟩
  by_cases hX : slobNorm s f = ⊤
  · rw [hX, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (by simp)]
    exact le_top
  have hL3 : eLpNorm f 3 volume < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 hX)
    rw [slobNorm_eq]; exact le_self_add
  have hloc : LocallyIntegrable f volume := MemLp.locallyIntegrable hL3 (by norm_num)
  have hcont := fun n => continuous_convK_kerN n hloc
  calc ∫⁻ y, ‖f y‖ₑ ^ p = ∫⁻ y, liminf (fun n => ‖convK (kerN n) f y‖ₑ ^ p) atTop := by
        refine lintegral_congr_ae ((ae_tendsto_convK_kerN hloc).mono fun y hy => ?_)
        exact (((ENNReal.continuous_rpow_const.tendsto _).comp
          ((continuous_eNorm.tendsto _).comp hy)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ y, ‖convK (kerN n) f y‖ₑ ^ p) atTop :=
        lintegral_liminf_le fun n => ((hcont n).measurable.eNorm.pow_const _)
    _ ≤ C * slobNorm s f ^ p := by
        refine liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => ?_)
        exact (hb _ (hcont n)).trans (mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (slobNorm_convK_kerN_le s n hf hloc) hp0.le))
    _ ≤ _ := mul_le_mul' le_self_add le_rfl

/-- **The embedding `W^{s,3}(ℝ³) ⊂ L^p`, `3 ≤ p < 3 + 3s`** (statement agreed with A1). -/
theorem eLpNorm_le_slobNorm_of_lt {s p : ℝ} (hs : 0 < s) (_hs1 : s < 1) (hp : 3 ≤ p)
    (hps : p < 3 + 3 * s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝔼 → ℂ, Measurable f →
      eLpNorm f (ENNReal.ofReal p) volume ≤ C * slobNorm s f := by
  obtain ⟨C, hC, hb⟩ := lintegral_rpow_le_slobNorm' hs hp hps
  have hp0 : 0 < p := by linarith
  refine ⟨C ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hC, fun f hf => ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc (∫⁻ x, ‖f x‖ₑ ^ p) ^ (1 / p) ≤ (C * slobNorm s f ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (hb f hf) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end MathlibExt.Analysis.Scattering.UnboundedMagneticEmbedLp3D
