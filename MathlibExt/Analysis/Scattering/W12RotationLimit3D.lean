/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationTest3D
public import MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D

/-!
# The tested kernel in the limit `T → ∞` (RC1 rung R3c, part 3a)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Lemma 3.4: with the rotation test at angle
`λ/τ`, the diagonal of the kernel of `Z Q_T` converges, uniformly in the frame, in `θ` and in
`τ ∈ [T, 2T]`, to the limit symbol at the bounded frequency `λ b'(θ)`.

* `enorm_trW_comp_le`: `|tr_W (Z X)| ≤ ‖Z‖ trNorm_W X`.
* `circleFreq_add_circMap`: on the graph of `circMap s` the kernel frequency is
  `ξ = τ (b(θ) - b(θ - s))` with `b(θ) = cos θ e₂ + sin θ e₃` (`circB`);
  `norm_rotFreq_le : ‖ξ‖ ≤ |τ s|` and `norm_rotFreq_sub_le : ‖ξ - τ s b'(θ)‖ ≤ |τ| s²` for `|s| ≤ 1`.
* `symK r V G ξ = -½‖ξ‖² r̂(ξ) - i ∑ ξₘ Ĝₘ(ξ) + V̂(ξ)` (`freeKerQ_eq_symK`), its `L¹` stability
  `norm_symK_sub_le` and continuity `continuous_symK`.
* `rotKernel_uniform_limit`: if `‖r_T‖₁ → 0`, `G_T → g` and `V_T → w` in `L¹`, then eventually
  `|K_T(circMap (λ/τ) θ, θ) - symK 0 w g (λ b'(θ))| ≤ ε` for all `τ ∈ [T, 2T]`, frames and `θ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RotationLimit3D

open MeasureTheory Filter Set Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12FreeKernel3D
open MathlibExt.Analysis.Scattering.W12FreeKernelSymbol3D
open MathlibExt.Analysis.Scattering.W12TraceIdentity3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: a tested trace is bounded by the trace norm -/

theorem trW_smul_comp (c : ℂ) (Z X : Weights →L[ℂ] Weights) :
    trW ((c • Z) ∘L X) = c * trW (Z ∘L X) := by
  simp only [trW, trB, ContinuousLinearMap.comp_apply, smul_apply,
    inner_smul_right]
  exact tsum_mul_left

/-- **A tested trace is bounded by the trace norm**: `|tr_W (Z X)| ≤ ‖Z‖ · trNorm_W X`. -/
theorem enorm_trW_comp_le (Z X : Weights →L[ℂ] Weights) :
    ‖trW (Z ∘L X)‖ₑ ≤ ‖Z‖ₑ * trNormW X := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · simp [trW, trB]
  have hn : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  set Z' : Weights →L[ℂ] Weights := ((‖Z‖⁻¹ : ℝ) : ℂ) • Z
  have hZ' : ‖Z'‖ ≤ 1 := by
    simp only [Z', norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [inv_mul_cancel₀ hn.ne']
  have hle : ‖trW (Z' ∘L X)‖ₑ ≤ trNormW X := by
    rw [trNormW_eq]
    exact le_iSup (fun W : {W : Weights →L[ℂ] Weights // ‖W‖ ≤ 1} => ‖trW (W.1 ∘L X)‖ₑ)
      ⟨Z', hZ'⟩
  have he : trW (Z ∘L X) = ((‖Z‖ : ℝ) : ℂ) * trW (Z' ∘L X) := by
    rw [trW_smul_comp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne',
      Complex.ofReal_one, one_mul]
  rw [he, eNorm_mul]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_norm]

/-! ## Section 2: the frequency along the graph of the circle map -/

/-- The unit circle `b(θ) = cos θ e₂ + sin θ e₃` of the frame. -/
def circB (F : HabFrame) (e3 : R3) (θ : ℝ) : R3 := Real.cos θ • F.e2 + Real.sin θ • e3

/-- Its derivative `b'(θ) = -sin θ e₂ + cos θ e₃`. -/
def circB' (F : HabFrame) (e3 : R3) (θ : ℝ) : R3 := (-Real.sin θ) • F.e2 + Real.cos θ • e3

theorem continuous_circB' (F : HabFrame) (e3 : R3) : Continuous (circB' F e3) := by
  unfold circB'
  fun_prop

variable (F : HabFrame) {e3 : R3}

/-- **The kernel frequency on the graph of `circMap s`**: `ξ = τ (b(θ) - b(θ - s))`. -/
theorem circleFreq_add_circMap (τ s θ : ℝ) :
    circleFreq τ F e3 θ + circleFreq τ F.neg e3 (circMap s θ) =
      τ • (circB F e3 θ - circB F e3 (θ - s)) := by
  have hc : Real.cos (circMap s θ) = Real.cos (θ - s) := by
    rw [cos_circMap, ← Real.cos_neg, neg_sub]
  have hs : Real.sin (circMap s θ) = -Real.sin (θ - s) := by
    rw [sin_circMap, ← neg_sub θ s, Real.sin_neg]
  simp only [circleFreq, HabFrame.neg, circB, hc, hs]
  module

theorem norm_comb_sq (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) (a b : ℝ) :
    ‖a • F.e2 + b • e3‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have h32 : inner ℝ e3 F.e2 = 0 := by rw [real_inner_comm]; exact h23
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h23, h32]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, F.norm_e2, he3]
  ring

theorem norm_circB' (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) (θ : ℝ) :
    ‖circB' F e3 θ‖ = 1 := by
  have h := norm_comb_sq F he3 h23 (-Real.sin θ) (Real.cos θ)
  rw [neg_sq, Real.sin_sq_add_cos_sq] at h
  unfold circB'
  have h0 := norm_nonneg ((-Real.sin θ) • F.e2 + Real.cos θ • e3)
  nlinarith [h]

theorem norm_rotFreq_le (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) (τ s θ : ℝ) :
    ‖τ • (circB F e3 θ - circB F e3 (θ - s))‖ ≤ |τ| * |s| := by
  have e : circB F e3 θ - circB F e3 (θ - s) =
      (Real.cos θ - Real.cos (θ - s)) • F.e2 + (Real.sin θ - Real.sin (θ - s)) • e3 := by
    simp only [circB]
    module
  have h2 := norm_comb_sq F he3 h23 (Real.cos θ - Real.cos (θ - s))
    (Real.sin θ - Real.sin (θ - s))
  have hcos := Real.one_sub_sq_div_two_le_cos (x := s)
  have hid : (Real.cos θ - Real.cos (θ - s)) ^ 2 + (Real.sin θ - Real.sin (θ - s)) ^ 2 =
      2 - 2 * Real.cos s := by
    rw [Real.cos_sub, Real.sin_sub]
    linear_combination (2 - 2 * Real.cos s) * Real.sin_sq_add_cos_sq θ +
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq s
  rw [norm_smul, Real.norm_eq_abs, e]
  gcongr
  have h0 := norm_nonneg ((Real.cos θ - Real.cos (θ - s)) • F.e2 +
    (Real.sin θ - Real.sin (θ - s)) • e3)
  have hs0 := abs_nonneg s
  rw [hid] at h2
  nlinarith [sq_abs s]

theorem sq_sub_sin_le {s : ℝ} (hs : |s| ≤ 1) : (s - Real.sin s) ^ 2 ≤ s ^ 4 / 36 := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t - Real.sin t) ^ 2 ≤ t ^ 4 / 36 := by
    intro t ht0 ht1
    have h1 : 0 ≤ t - Real.sin t := sub_nonneg.mpr (Real.sin_le ht0)
    have h2 : t - Real.sin t ≤ t ^ 3 / 6 := by
      rcases ht0.eq_or_lt with h | h
      · rw [← h, Real.sin_zero]; norm_num
      · linarith [Real.sin_gt_sub_cube h]
    have h3 : t ^ 3 / 6 ≤ t ^ 2 / 6 := by
      have : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      linarith
    nlinarith [sq_nonneg t]
  rcases le_or_gt 0 s with h | h
  · exact key s h (by rwa [abs_of_nonneg h] at hs)
  · have := key (-s) (by linarith) (by rw [abs_of_neg h] at hs; linarith)
    rw [Real.sin_neg] at this
    nlinarith [this]

/-- **First-order expansion of the rotated frequency**: `‖ξ - τ s b'(θ)‖ ≤ |τ| s²`. -/
theorem norm_rotFreq_sub_le (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) (τ θ : ℝ) {s : ℝ}
    (hs : |s| ≤ 1) :
    ‖τ • (circB F e3 θ - circB F e3 (θ - s)) - (τ * s) • circB' F e3 θ‖ ≤ |τ| * s ^ 2 := by
  set A := Real.cos θ - Real.cos (θ - s) + s * Real.sin θ
  set B := Real.sin θ - Real.sin (θ - s) - s * Real.cos θ
  have e : τ • (circB F e3 θ - circB F e3 (θ - s)) - (τ * s) • circB' F e3 θ =
      τ • (A • F.e2 + B • e3) := by
    simp only [circB, circB', A, B]
    module
  have h2 := norm_comb_sq F he3 h23 A B
  have hid : A ^ 2 + B ^ 2 = (1 - Real.cos s) ^ 2 + (s - Real.sin s) ^ 2 := by
    simp only [A, B]
    rw [Real.cos_sub, Real.sin_sub]
    linear_combination ((1 - Real.cos s) ^ 2 + (s - Real.sin s) ^ 2) * Real.sin_sq_add_cos_sq θ
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := s)
  have hc2 := Real.cos_le_one s
  have hsin := sq_sub_sin_le hs
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hbound : A ^ 2 + B ^ 2 ≤ (s ^ 2) ^ 2 := by
    rw [hid]
    have : (1 - Real.cos s) ^ 2 ≤ (s ^ 2 / 2) ^ 2 := by
      have h0 : 0 ≤ 1 - Real.cos s := by linarith
      exact pow_le_pow_left₀ h0 (by linarith) 2
    nlinarith [sq_nonneg s]
  rw [e, norm_smul, Real.norm_eq_abs]
  gcongr
  have h0 := norm_nonneg (A • F.e2 + B • e3)
  have hn : ‖A • F.e2 + B • e3‖ ^ 2 ≤ (s ^ 2) ^ 2 := h2 ▸ hbound
  exact (pow_le_pow_iff_left₀ h0 (sq_nonneg s) two_ne_zero).mp hn

/-! ## Section 3: the scalar symbol, its `L¹` stability and continuity -/

/-- The free-response symbol `-½‖ξ‖² r̂(ξ) - i ∑ₘ ξₘ Ĝₘ(ξ) + V̂(ξ)`. -/
def symK (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (ξ : R3) : ℂ :=
  -(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * pairFT r ξ
    - Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (G m) ξ + pairFT V ξ

include F in
theorem freeKerQ_eq_symK {τ : ℝ} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0)
    (h23 : inner ℝ F.e2 e3 = 0) (r V : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (θ' θ : ℝ) :
    freeKerQ τ F e3 r V G θ' θ =
      symK r V G (circleFreq τ F e3 θ + circleFreq τ F.neg e3 θ') :=
  freeKerQ_symbol F he3 h13 h23 r V G θ' θ

theorem norm_exp_I_inner (ξ x : R3) :
    ‖Complex.exp (Complex.I * (inner ℝ ξ x : ℝ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem integrable_pairFT_integrand {s : R3 → ℂ} (hs : Integrable s) (ξ : R3) :
    Integrable fun x => s x * Complex.exp (Complex.I * (inner ℝ ξ x : ℝ)) := by
  refine hs.norm.mono' (hs.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_))
    (Eventually.of_forall fun x => ?_)
  · fun_prop
  · rw [norm_mul, norm_exp_I_inner, mul_one]

theorem pairFT_sub {s s' : R3 → ℂ} (hs : Integrable s) (hs' : Integrable s') (ξ : R3) :
    pairFT (fun x => s x - s' x) ξ = pairFT s ξ - pairFT s' ξ := by
  simp only [pairFT, sub_mul]
  exact integral_sub (integrable_pairFT_integrand hs ξ) (integrable_pairFT_integrand hs' ξ)

theorem norm_pairFT_le (s : R3 → ℂ) (ξ : R3) : ‖pairFT s ξ‖ ≤ ∫ x, ‖s x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  ext x
  rw [norm_mul, norm_exp_I_inner, mul_one]

theorem continuous_pairFT {s : R3 → ℂ} (hs : Integrable s) : Continuous (pairFT s) := by
  refine continuous_of_dominated (bound := fun x => ‖s x‖)
    (fun ξ => (integrable_pairFT_integrand hs ξ).aestronglyMeasurable)
    (fun ξ => Eventually.of_forall fun x => ?_) hs.norm (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, norm_exp_I_inner, mul_one]
  · fun_prop

theorem continuous_symK {r V : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hr : Integrable r)
    (hV : Integrable V) (hG : ∀ m, Integrable (G m)) : Continuous (symK r V G) := by
  have hr' := continuous_pairFT hr
  have hV' := continuous_pairFT hV
  have hG' := fun m => continuous_pairFT (hG m)
  unfold symK
  refine ((continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_norm).pow 2))).mul hr').sub
    (continuous_const.mul (continuous_finsetSum _ fun m _ => ?_)) |>.add hV'
  exact (Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ m))).mul (hG' m)

/-- **`L¹` stability of the symbol.** -/
theorem norm_symK_sub_le {r r' V V' : R3 → ℂ} {G G' : Fin 3 → R3 → ℂ} (hr : Integrable r)
    (hr' : Integrable r') (hV : Integrable V) (hV' : Integrable V') (hG : ∀ m, Integrable (G m))
    (hG' : ∀ m, Integrable (G' m)) (ξ : R3) :
    ‖symK r V G ξ - symK r' V' G' ξ‖ ≤
      ‖ξ‖ ^ 2 / 2 * (∫ x, ‖r x - r' x‖) + ‖ξ‖ * ∑ m, (∫ x, ‖G m x - G' m x‖) +
        ∫ x, ‖V x - V' x‖ := by
  have e : symK r V G ξ - symK r' V' G' ξ =
      -(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * pairFT (fun x => r x - r' x) ξ
        - Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (fun x => G m x - G' m x) ξ
        + pairFT (fun x => V x - V' x) ξ := by
    simp only [symK, pairFT_sub hr hr', pairFT_sub hV hV', pairFT_sub (hG _) (hG' _), mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [e]
  have h1 : ‖-(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * pairFT (fun x => r x - r' x) ξ‖ ≤
      ‖ξ‖ ^ 2 / 2 * (∫ x, ‖r x - r' x‖) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have := norm_pairFT_le (fun x => r x - r' x) ξ
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    nlinarith [sq_nonneg ‖ξ‖]
  have h2 : ‖Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (fun x => G m x - G' m x) ξ‖ ≤
      ‖ξ‖ * ∑ m, ∫ x, ‖G m x - G' m x‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (PiLp.norm_apply_le ξ m) (norm_pairFT_le _ ξ) (norm_nonneg _)
      (norm_nonneg _)
  have h3 := norm_pairFT_le (fun x => V x - V' x) ξ
  calc _ ≤ ‖-(1 / 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) * pairFT (fun x => r x - r' x) ξ‖
        + ‖Complex.I * ∑ m, ((ξ m : ℝ) : ℂ) * pairFT (fun x => G m x - G' m x) ξ‖
        + ‖pairFT (fun x => V x - V' x) ξ‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ _ := add_le_add (add_le_add h1 h2) h3

/-! ## Section 4: the uniform limit of the tested kernel -/

/-- **The tested kernel converges uniformly** (proof of Lemma 3.4): if `‖r_T‖₁ → 0`,
`G_T → g` and `V_T → w` in `L¹`, then for every `ε > 0`, eventually in `T`, for all
`τ ∈ [T, 2T]`, all frames `(F, e₃)` and all `θ`,
`|K_T(circMap (λ/τ) θ, θ) - symK 0 w g (λ b'(θ))| ≤ ε`. -/
theorem rotKernel_uniform_limit {rT VT : ℝ → R3 → ℂ} {GT : ℝ → Fin 3 → R3 → ℂ}
    {w : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hrT : ∀ T, Integrable (rT T))
    (hVT : ∀ T, Integrable (VT T)) (hGT : ∀ T m, Integrable (GT T m)) (hw : Integrable w)
    (hg : ∀ m, Integrable (g m)) (hr : Tendsto (fun T => ∫ x, ‖rT T x‖) atTop (𝓝 0))
    (hV : Tendsto (fun T => ∫ x, ‖VT T x - w x‖) atTop (𝓝 0))
    (hG : ∀ m, Tendsto (fun T => ∫ x, ‖GT T m x - g m x‖) atTop (𝓝 0)) (lam : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ τ ∈ Icc T (2 * T), ∀ (F : HabFrame) (e3 : R3), ‖e3‖ = 1 →
      inner ℝ F.e1 e3 = 0 → inner ℝ F.e2 e3 = 0 → ∀ θ : ℝ,
        ‖freeKerQ τ F e3 (rT T) (VT T) (GT T) (circMap (lam / τ) θ) θ -
          symK (fun _ => 0) w g (lam • circB' F e3 θ)‖ ≤ ε := by
  -- uniform continuity of the limit symbol on the ball of radius `|λ|`
  have hk := continuous_symK (integrable_zero R3 ℂ volume) hw hg
  have huc := (isCompact_closedBall (0 : R3) |lam|).uniformContinuousOn_of_continuous
    hk.continuousOn
  obtain ⟨δ, hδ, hδk⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  -- the coefficient error tends to zero
  set E : ℝ → ℝ := fun T => lam ^ 2 / 2 * (∫ x, ‖rT T x‖) +
    |lam| * ∑ m, (∫ x, ‖GT T m x - g m x‖) + ∫ x, ‖VT T x - w x‖ with hE
  have hEt : Tendsto E atTop (𝓝 0) := by
    have := ((hr.const_mul (lam ^ 2 / 2)).add
      ((tendsto_finsetSum Finset.univ fun m _ => hG m).const_mul |lam|)).add hV
    simpa [hE] using this
  have hEv : ∀ᶠ T in atTop, E T < ε / 2 := hEt.eventually (gt_mem_nhds (by linarith))
  have hTv : ∀ᶠ T : ℝ in atTop, lam ^ 2 / δ + |lam| + 1 ≤ T := eventually_ge_atTop _
  filter_upwards [hEv, hTv] with T hET hT τ hτ F e3 he3 h13 h23 θ
  have hlam0 := abs_nonneg lam
  have hT0 : 0 < T := by have := div_nonneg (sq_nonneg lam) hδ.le; linarith
  have hτ0 : 0 < τ := hT0.trans_le hτ.1
  have hTτ : T ≤ τ := hτ.1
  set s := lam / τ with hsdef
  have hτs : τ * s = lam := by rw [hsdef]; field_simp
  have habs : |s| ≤ 1 := by
    rw [hsdef, abs_div, abs_of_pos hτ0, div_le_one hτ0]
    have := div_nonneg (sq_nonneg lam) hδ.le
    linarith
  set ξ := circleFreq τ F e3 θ + circleFreq τ F.neg e3 (circMap s θ) with hξ
  have hξe : ξ = τ • (circB F e3 θ - circB F e3 (θ - s)) := circleFreq_add_circMap F τ s θ
  have hξn : ‖ξ‖ ≤ |lam| := by
    rw [hξe]
    refine (norm_rotFreq_le F he3 h23 τ s θ).trans_eq ?_
    rw [← abs_mul, hτs]
  have hξd : ‖ξ - lam • circB' F e3 θ‖ < δ := by
    rw [hξe, ← hτs]
    refine (norm_rotFreq_sub_le F he3 h23 τ θ habs).trans_lt ?_
    rw [abs_of_pos hτ0]
    have hsq : τ * s ^ 2 = lam ^ 2 / τ := by rw [← hτs]; field_simp
    rw [hsq, div_lt_iff₀ hτ0]
    have h1 : lam ^ 2 / δ < τ := by linarith
    rw [div_lt_iff₀ hδ] at h1
    linarith
  have hb : ‖lam • circB' F e3 θ‖ = |lam| := by
    rw [norm_smul, norm_circB' F he3 h23, mul_one, Real.norm_eq_abs]
  rw [freeKerQ_eq_symK F he3 h13 h23]
  rw [← hξ]
  have hA : ‖symK (rT T) (VT T) (GT T) ξ - symK (fun _ => 0) w g ξ‖ < ε / 2 := by
    refine (norm_symK_sub_le (hrT T) (integrable_zero R3 ℂ volume) (hVT T) hw (hGT T) hg ξ).trans_lt
      (lt_of_le_of_lt ?_ hET)
    simp only [Pi.zero_apply, sub_zero, hE]
    have hn0 : 0 ≤ ∫ x, ‖rT T x‖ := integral_nonneg fun _ => norm_nonneg _
    have hg0 : 0 ≤ ∑ m, ∫ x, ‖GT T m x - g m x‖ :=
      Finset.sum_nonneg fun m _ => integral_nonneg fun _ => norm_nonneg _
    have hsq : ‖ξ‖ ^ 2 ≤ lam ^ 2 := by
      rw [← sq_abs lam]; exact pow_le_pow_left₀ (norm_nonneg _) hξn 2
    gcongr
  have hB : ‖symK (fun _ => 0) w g ξ - symK (fun _ => 0) w g (lam • circB' F e3 θ)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    refine hδk ξ ?_ (lam • circB' F e3 θ) ?_ ?_
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hξn
    · rw [Metric.mem_closedBall, dist_zero_right, hb]
    · rw [dist_eq_norm]; exact hξd
  calc _ ≤ ‖symK (rT T) (VT T) (GT T) ξ - symK (fun _ => 0) w g ξ‖ +
        ‖symK (fun _ => 0) w g ξ - symK (fun _ => 0) w g (lam • circB' F e3 θ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith

end MathlibExt.Analysis.Scattering.W12RotationLimit3D
