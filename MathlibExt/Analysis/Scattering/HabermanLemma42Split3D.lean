/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBernstein3D

/-!
# Haberman's Lemma 4.2 on `ℝ³`: the low/high modulation split (AH81, rung 4b-2)

On top of `HabermanBernstein3D` (rung 4b-1b, same namespace), for B. Haberman, arXiv:1410.2201,
Lemma 4.2, steps (1)–(3) of its proof.

`habLow τ F = {ξ | d(2πξ) ≤ τ/8}` is Haberman's `Q_l` region (`habMod` is the modulation `d`), its
complement the `Q_h` region. For a Schwartz `u` the pieces are `habLowPart τ F g = 𝓕⁻ (1_{low} g)`
and `habHighPart τ F g = 𝓕⁻ (1_{high} g)` applied to `g = 𝓕 u` and to `g = 𝓕 (∂_v u)`.

Per-piece bounds, with `X = ‖u‖²_{X^{1/2}_ζ}` (`habX τ F (1/2) u`):
* `norm_le_of_mem_habLow`: the low region lies in `‖ξ‖ ≤ τ/2`;
* `eLpNorm_habLowPart_six_le`: `‖u_l‖₆ ≤ C X^{1/2}` (rung 3's low half of (13));
* `eLpNorm_habHighPart_two_sq_le`: `‖u_h‖₂² ≤ (5/τ²) X`;
* `eLpNorm_habHighPart_deriv_two_sq_le`: `‖(∂_v u)_h‖₂² ≤ 80 ‖v‖² X` (Haberman's (11));
* `eLpNorm_habLowPart_deriv_six_le`: `‖(∂_v u)_l‖₆ ≤ (τ/2) ‖∂_v habKer‖₁ ‖u_l‖₆` (Bernstein).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform LineDeriv
open scoped ENNReal SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Haberman's low-modulation region `{d(2πξ) ≤ τ/8}`. -/
def habLow (τ : ℝ) (F : HabFrame) : Set R3 := {ξ | habMod τ F (freq ξ) ≤ τ / 8}

/-- `𝓕⁻ (1_{low} g)`. -/
def habLowPart (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) : R3 → ℂ := 𝓕⁻ ((habLow τ F).indicator g)

/-- `𝓕⁻ (1_{high} g)`. -/
def habHighPart (τ : ℝ) (F : HabFrame) (g : R3 → ℂ) : R3 → ℂ := 𝓕⁻ ((habLow τ F)ᶜ.indicator g)

theorem measurableSet_habLow (τ : ℝ) (F : HabFrame) : MeasurableSet (habLow τ F) :=
  measurableSet_le (continuous_habMod τ F).measurable measurable_const

theorem norm_le_of_mem_habLow {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {ξ : R3}
    (h : ξ ∈ habLow τ F) : ‖ξ‖ ≤ τ / 2 := by
  obtain ⟨h1, -, h3⟩ := sub_mem_habCyl0_of_habMod_le (l := τ / 8) (by linarith) (by positivity) F h
  set x := freq ξ - τ • F.e2
  have hx : ‖x‖ ^ 2 = perpSq F.e1 x + inner ℝ F.e1 x ^ 2 := by simp [perpSq]
  have hi : inner ℝ F.e1 x ^ 2 ≤ (τ / 8) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hx2 : ‖x‖ ≤ τ + 2 * (τ / 8) := by
    have : ‖x‖ ^ 2 ≤ (τ + 2 * (τ / 8)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  have hk : ‖freq ξ‖ ≤ ‖x‖ + τ := by
    calc ‖freq ξ‖ = ‖x + τ • F.e2‖ := by simp [x]
      _ ≤ ‖x‖ + ‖τ • F.e2‖ := norm_add_le _ _
      _ = ‖x‖ + τ := by rw [norm_smul, F.norm_e2, Real.norm_of_nonneg hτ.le, mul_one]
  have hf : ‖freq ξ‖ = 2 * π * ‖ξ‖ := by
    rw [freq, norm_smul, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) (norm_nonneg ξ)]

theorem habSym_ge_of_not_mem_habLow {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {ξ : R3}
    (h : ξ ∉ habLow τ F) : τ ^ 2 / 5 ≤ ‖habSym τ F (freq ξ)‖ :=
  habSym_norm_ge_far hτ F (not_le.1 h)

/-- Haberman's (10) in the form used by (11): off the low region, `|2πξ|² ≤ 80 |p_ζ(2πξ)|`. -/
theorem norm_freq_sq_le_of_not_mem_habLow {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {ξ : R3}
    (h : ξ ∉ habLow τ F) : ‖freq ξ‖ ^ 2 ≤ 80 * ‖habSym τ F (freq ξ)‖ := by
  by_cases hk : 4 * τ ≤ ‖freq ξ‖
  · have := half_norm_sq_le_norm_habSym hτ.le F hk; nlinarith [sq_nonneg ‖freq ξ‖]
  · have := habSym_ge_of_not_mem_habLow hτ F h
    have h0 : 0 ≤ ‖freq ξ‖ := norm_nonneg _
    nlinarith

theorem fourier_lineDeriv_apply (u : 𝓢(R3, ℂ)) (v ξ : R3) :
    (𝓕 (∂_{v} u) : 𝓢(R3, ℂ)) ξ = (2 * π * Complex.I) * (inner ℝ ξ v : ℝ) * (𝓕 u : 𝓢(R3, ℂ)) ξ := by
  have : (inner ℝ · v : R3 → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, smul_eq_mul, Complex.real_smul]
  ring

/-- Low half of (13) for the sharp low piece. -/
theorem eLpNorm_habLowPart_six_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    eLpNorm (habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))) 6 volume ≤
      habLowConst * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) := by
  have hS := measurableSet_habLow τ F
  set H : 𝓢(R3, ℂ) := 𝓕 u
  refine habLemma33_low_of_measurable hτ F (H.continuous.measurable.indicator hS)
    (H.integrable.indicator hS) ((H.memLp 2).indicator hS.nullMeasurableSet) (fun ξ => ?_)
    (fun ξ h0 => ?_)
  · by_cases h : ξ ∈ habLow τ F
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  · have h : ξ ∈ habLow τ F := by by_contra hc; exact h0 (indicator_of_notMem hc _)
    rw [mem_closedBall_zero_iff]
    refine (norm_le_of_mem_habLow hτ F h).trans ?_
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_four]

/-- Squared `L²` norm of an `𝓕⁻` of an integrable `L²` function, on the Fourier side. -/
theorem eLpNorm_fourierInv_two_sq {G : R3 → ℂ} (h₁ : Integrable G) (h₂ : MemLp G 2) :
    eLpNorm (𝓕⁻ G) 2 volume ^ 2 = ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 := by
  rw [eLpNorm_fourierInv_two_eq h₁ h₂, eLpNorm_two_pow h₁.1]

/-- `‖g_h‖₂² ≤ (5/τ²) ‖g‖²_{X}` for any `g` (Fourier side), `|p| ≥ τ²/5` off the low region. -/
theorem lintegral_high_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (G : R3 → ℂ) :
    ∫⁻ ξ, ‖(habLow τ F)ᶜ.indicator G ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (5 / τ ^ 2) * habXHat τ F (1 / 2) G := by
  rw [habXHat, two_mul_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  by_cases h : ξ ∈ habLow τ F
  · simp [indicator_of_notMem (notMem_compl_iff.2 h)]
  rw [indicator_of_mem (mem_compl h), ENNReal.rpow_one]
  have hp := habSym_ge_of_not_mem_habLow hτ F h
  have h1 : 1 ≤ ENNReal.ofReal (5 / τ ^ 2) * (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (5 / τ ^ 2 * ‖habSym τ F (freq ξ)‖) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      _ = ENNReal.ofReal (5 / τ ^ 2) * ‖habSym τ F (freq ξ)‖ₑ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      _ ≤ _ := mul_le_mul' le_rfl le_self_add
  calc ‖G ξ‖ₑ ^ 2 = 1 * ‖G ξ‖ₑ ^ 2 := (one_mul _).symm
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1 le_rfl

theorem eLpNorm_habHighPart_two_sq_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    eLpNorm (habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))) 2 volume ^ 2 ≤
      ENNReal.ofReal (5 / τ ^ 2) * habX τ F (1 / 2) u := by
  have hS := (measurableSet_habLow τ F).compl
  set H : 𝓢(R3, ℂ) := 𝓕 u
  rw [habHighPart, eLpNorm_fourierInv_two_sq (H.integrable.indicator hS)
    ((H.memLp 2).indicator hS.nullMeasurableSet)]
  exact lintegral_high_le hτ F _

/-- Haberman's (11) for one derivative: `‖(∂_v u)_h‖₂² ≤ 80 ‖v‖² ‖u‖²_X`. -/
theorem eLpNorm_habHighPart_deriv_two_sq_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame)
    (u : 𝓢(R3, ℂ)) (v : R3) :
    eLpNorm (habHighPart τ F (𝓕 (∂_{v} u) : 𝓢(R3, ℂ))) 2 volume ^ 2 ≤
      ENNReal.ofReal (80 * ‖v‖ ^ 2) * habX τ F (1 / 2) u := by
  have hS := (measurableSet_habLow τ F).compl
  set H : 𝓢(R3, ℂ) := 𝓕 (∂_{v} u)
  rw [habHighPart, eLpNorm_fourierInv_two_sq (H.integrable.indicator hS)
    ((H.memLp 2).indicator hS.nullMeasurableSet), habX, habXHat, two_mul_half,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  by_cases h : ξ ∈ habLow τ F
  · simp [indicator_of_notMem (notMem_compl_iff.2 h)]
  rw [indicator_of_mem (mem_compl h), ENNReal.rpow_one]
  have hk := norm_freq_sq_le_of_not_mem_habLow hτ F h
  have hH : ‖H ξ‖ ≤ ‖freq ξ‖ * ‖v‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ := by
    rw [fourier_lineDeriv_apply, norm_mul, norm_mul]
    have hi : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
    have hf : ‖freq ξ‖ = 2 * π * ‖ξ‖ := by
      rw [freq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [h2, Complex.norm_real, Real.norm_eq_abs, hf]
    have := Real.pi_pos
    have h0 := norm_nonneg ((𝓕 u : 𝓢(R3, ℂ)) ξ)
    calc 2 * π * |inner ℝ ξ v| * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖
        ≤ 2 * π * (‖ξ‖ * ‖v‖) * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ := by gcongr
      _ = _ := by ring
  have hsq : ‖H ξ‖ ^ 2 ≤ 80 * ‖v‖ ^ 2 * ‖habSym τ F (freq ξ)‖ *
      ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ ^ 2 := by
    calc ‖H ξ‖ ^ 2 ≤ (‖freq ξ‖ * ‖v‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hH 2
      _ = ‖freq ξ‖ ^ 2 * ‖v‖ ^ 2 * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ ^ 2 := by ring
      _ ≤ (80 * ‖habSym τ F (freq ξ)‖) * ‖v‖ ^ 2 * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ ^ 2 := by gcongr
      _ = _ := by ring
  calc ‖H ξ‖ₑ ^ 2 = ENNReal.ofReal (‖H ξ‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal (80 * ‖v‖ ^ 2 * ‖habSym τ F (freq ξ)‖ * ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq
    _ = ENNReal.ofReal (80 * ‖v‖ ^ 2) * ‖habSym τ F (freq ξ)‖ₑ *
          ‖(𝓕 u : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_self_add le_rfl)

/-- Bernstein for the low piece: `‖(∂_v u)_l‖₆ ≤ (τ/2) ‖∂_v habKer‖₁ ‖u_l‖₆`. -/
theorem eLpNorm_habLowPart_deriv_six_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ))
    (v : R3) :
    eLpNorm (habLowPart τ F (𝓕 (∂_{v} u) : 𝓢(R3, ℂ))) 6 volume ≤
      ENNReal.ofReal (τ / 2) * eLpNorm (habBernKer v : R3 → ℂ) 1 volume *
        eLpNorm (habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))) 6 volume := by
  have hS := measurableSet_habLow τ F
  set H : 𝓢(R3, ℂ) := 𝓕 u
  have e : (habLow τ F).indicator ⇑(𝓕 (∂_{v} u) : 𝓢(R3, ℂ)) =
      fun ξ => (2 * π * Complex.I) * (inner ℝ ξ v : ℝ) * (habLow τ F).indicator ⇑H ξ := by
    ext ξ
    by_cases h : ξ ∈ habLow τ F
    · rw [indicator_of_mem h, indicator_of_mem h, fourier_lineDeriv_apply]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [habLowPart, e]
  exact eLpNorm_fourierInv_inner_mul_le (by norm_num) (by norm_num) (H.integrable.indicator hS)
    (by positivity) (fun ξ hξ => indicator_of_notMem
      (fun h => absurd (norm_le_of_mem_habLow hτ F h) (not_le.2 hξ)) _) v

/-! ### Assembly: the remainder of `∫ a·∇(u v)` after removing the low–low part -/

instance habHolder362 : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 := by
  rw [ENNReal.holderTriple_iff]
  have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h6 : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h3, h6, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Hölder with exponents `(3, 6, 2)`. -/
theorem lintegral_mul3_le {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖a x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ ≤
      eLpNorm a 3 volume * eLpNorm f 6 volume * eLpNorm g 2 volume := by
  have h1 : eLpNorm (a • f) 2 volume ≤ eLpNorm a 3 volume * eLpNorm f 6 volume :=
    eLpNorm_smul_le_mul_eLpNorm ha hf
  have h2 : eLpNorm ((a • f) • g) 1 volume ≤ eLpNorm (a • f) 2 volume * eLpNorm g 2 volume :=
    eLpNorm_smul_le_mul_eLpNorm (ha.smul hf) hg
  calc ∫⁻ x, ‖a x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ = eLpNorm ((a • f) • g) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · simp [eNorm_mul]
        · exact (ha.smul hf).smul hg
    _ ≤ _ := h2.trans (mul_le_mul' h1 le_rfl)

/-- The coordinate vector `e_j`. -/
def habE (j : Fin 3) : R3 := EuclideanSpace.single j (1 : ℝ)

theorem norm_habE (j : Fin 3) : ‖habE j‖ = 1 := by simp [habE]

/-- `∇(u v) · a = Σ_j a_j (u ∂_j v + v ∂_j u)`. -/
theorem fderiv_mul_apply_eq_sum (u v : 𝓢(R3, ℂ)) (a x : R3) :
    fderiv ℝ (fun y => u y * v y) x a =
      ∑ j, ((a j : ℝ) : ℂ) * (u x * (∂_{habE j} v) x + v x * (∂_{habE j} u) x) := by
  rw [fderiv_fun_mul u.differentiableAt v.differentiableAt]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a]
  simp only [map_sum, map_smul, add_apply, smul_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, smul_eq_mul,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, habE, Complex.real_smul]

theorem habLowPart_add_habHighPart (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) (x : R3) :
    habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x + habHighPart τ F (𝓕 u : 𝓢(R3, ℂ)) x = u x := by
  have hS := measurableSet_habLow τ F
  set H : 𝓢(R3, ℂ) := 𝓕 u
  have h := congrFun (fourierInv_add_of_integrable (H.integrable.indicator hS)
    (H.integrable.indicator hS.compl)) x
  rw [habLowPart, habHighPart, ← Pi.add_apply, ← h, indicator_self_add_compl,
    ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

theorem continuous_habLowPart (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    Continuous (habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))) :=
  continuous_fourierInv_of_integrable
    ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator (measurableSet_habLow τ F))

theorem continuous_habHighPart (τ : ℝ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    Continuous (habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))) :=
  continuous_fourierInv_of_integrable
    ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator (measurableSet_habLow τ F).compl)

/-- The low–low part `Σ_j a_j (u_l (∂_j v)_l + v_l (∂_j u)_l)` (frames `Fu` for `u`, `Fv` for
`v`); Lemma 4.2's main term (19), handled with Lemma 4.1 in the next rung. -/
def habLL (τ : ℝ) (Fu Fv : HabFrame) (a : R3 → R3) (u v : 𝓢(R3, ℂ)) (x : R3) : ℂ :=
  ∑ j, ((a x j : ℝ) : ℂ) *
    (habLowPart τ Fu (𝓕 u : 𝓢(R3, ℂ)) x * habLowPart τ Fv (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ)) x +
      habLowPart τ Fv (𝓕 v : 𝓢(R3, ℂ)) x * habLowPart τ Fu (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ)) x)

theorem habLowConst_ne_top : habLowConst ≠ ⊤ := by
  simp only [habLowConst]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩, ?_⟩ <;>
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

/-- The Bernstein constant `Σ_j ‖∂_j habKer‖₁`. -/
def habKB : ℝ≥0∞ := ∑ j, eLpNorm (habBernKer (habE j) : R3 → ℂ) 1 volume

theorem habKB_ne_top : habKB ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun j _ => ((habBernKer (habE j)).memLp 1).eLpNorm_lt_top.ne

theorem eLpNorm_habBernKer_le_habKB (j : Fin 3) :
    eLpNorm (habBernKer (habE j) : R3 → ℂ) 1 volume ≤ habKB :=
  Finset.single_le_sum (f := fun j => eLpNorm (habBernKer (habE j) : R3 → ℂ) 1 volume)
    (fun _ _ => zero_le) (Finset.mem_univ j)

theorem rpow_half_le_of_sq_le {x c X : ℝ≥0∞} (h : x ^ 2 ≤ c * X) :
    x ≤ c ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    at this
  norm_num at this
  exact this

/-- The five per-piece bounds for one factor, in terms of `s = ‖u‖_{X^{1/2}_ζ}`. -/
theorem habPieces_le {C13 : ℝ≥0∞}
    (h13 : ∀ {τ : ℝ}, 0 < τ → ∀ (F : HabFrame) (u : 𝓢(R3, ℂ)),
      eLpNorm (⇑u) 6 volume ≤ C13 * habX τ F (1 / 2) u ^ (1 / 2 : ℝ))
    {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (u : 𝓢(R3, ℂ)) :
    eLpNorm (habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))) 6 volume ≤
        habLowConst * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) ∧
      eLpNorm (habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))) 6 volume ≤
        (C13 + habLowConst) * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) ∧
      eLpNorm (habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))) 2 volume ≤
        ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) ∧
      (∀ j, eLpNorm (habHighPart τ F (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ))) 2 volume ≤
        ENNReal.ofReal 80 ^ (1 / 2 : ℝ) * habX τ F (1 / 2) u ^ (1 / 2 : ℝ)) ∧
      (∀ j, eLpNorm (habLowPart τ F (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ))) 6 volume ≤
        ENNReal.ofReal (τ / 2) * habKB * habLowConst * habX τ F (1 / 2) u ^ (1 / 2 : ℝ)) := by
  have hL6 := eLpNorm_habLowPart_six_le hτ F u
  refine ⟨hL6, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · have e : habHighPart τ F (𝓕 u : 𝓢(R3, ℂ)) =
        fun x => u x - habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x := by
      ext x; rw [← habLowPart_add_habHighPart τ F u x]; ring
    rw [e]
    calc eLpNorm (fun x => u x - habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x) 6 volume
        ≤ eLpNorm (⇑u) 6 volume + eLpNorm (habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))) 6 volume :=
          eLpNorm_sub_le (by norm_num)
      _ ≤ _ := by rw [add_mul]; exact add_le_add (h13 hτ F u) hL6
  · exact rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F u)
  · have := eLpNorm_habHighPart_deriv_two_sq_le hτ F u (habE j)
    rw [norm_habE, one_pow, mul_one] at this
    exact rpow_half_le_of_sq_le this
  · refine (eLpNorm_habLowPart_deriv_six_le hτ F u (habE j)).trans ?_
    rw [mul_assoc (ENNReal.ofReal (τ / 2) * habKB)]
    exact mul_le_mul' (mul_le_mul' le_rfl (eLpNorm_habBernKer_le_habKB j)) hL6

theorem ofReal_half_mul_ofReal_rpow {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal (τ / 2) * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (5 / 4) ^ (1 / 2 : ℝ) := by
  have e : ENNReal.ofReal (τ / 2) = ENNReal.ofReal (τ ^ 2 / 4) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [show τ ^ 2 / 4 = (τ / 2) ^ 2 by ring, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- **Haberman's Lemma 4.2, steps (1)–(3) of the proof** (`n = 3`, `s = 1`, `p = 3`): after
removing the low–low part `habLL`, the trilinear form `∫ ∇(u v) · a` is bounded by `‖a‖₃` alone:
`∫ |∇(u v)·a − habLL| ≤ C ‖a‖₃ ‖u‖_{X^{1/2}_{ζ_u}} ‖v‖_{X^{1/2}_{ζ_v}}`, for any two frames,
uniformly in `τ > 0`. The bound is in `L¹`, so no integrability is assumed. -/
theorem habLemma42_split : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ (Fu Fv : HabFrame)
    {a : R3 → R3}, AEStronglyMeasurable a volume → ∀ (u v : 𝓢(R3, ℂ)),
    ∫⁻ x, ‖fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ Fu Fv a u v x‖ₑ ≤
      C * eLpNorm a 3 volume * habX τ Fu (1 / 2) u ^ (1 / 2 : ℝ) *
        habX τ Fv (1 / 2) v ^ (1 / 2 : ℝ) := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set L := habLowConst
  set C0 : ℝ≥0∞ := (C13 + 2 * L) * ENNReal.ofReal 80 ^ (1 / 2 : ℝ) +
    ENNReal.ofReal (5 / 4) ^ (1 / 2 : ℝ) * habKB * L
  refine ⟨18 * C0, ?_, ?_⟩
  · have h80 : ENNReal.ofReal 80 ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have h54 : ENNReal.ofReal (5 / 4) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hL := habLowConst_ne_top
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hC13, ENNReal.mul_ne_top (by norm_num) hL⟩)
        h80
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top h54 habKB_ne_top) hL
  intro τ hτ Fu Fv a ha u v
  set A := eLpNorm a 3 volume
  set su := habX τ Fu (1 / 2) u ^ (1 / 2 : ℝ)
  set sv := habX τ Fv (1 / 2) v ^ (1 / 2 : ℝ)
  obtain ⟨uL6, uH6, uH2, duH2, duL6⟩ := habPieces_le h13 hτ Fu u
  obtain ⟨vL6, vH6, vH2, dvH2, dvL6⟩ := habPieces_le h13 hτ Fv v
  -- pieces
  set uL := habLowPart τ Fu (𝓕 u : 𝓢(R3, ℂ))
  set uH := habHighPart τ Fu (𝓕 u : 𝓢(R3, ℂ))
  set vL := habLowPart τ Fv (𝓕 v : 𝓢(R3, ℂ))
  set vH := habHighPart τ Fv (𝓕 v : 𝓢(R3, ℂ))
  set duL : Fin 3 → R3 → ℂ := fun j => habLowPart τ Fu (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ))
  set duH : Fin 3 → R3 → ℂ := fun j => habHighPart τ Fu (𝓕 (∂_{habE j} u) : 𝓢(R3, ℂ))
  set dvL : Fin 3 → R3 → ℂ := fun j => habLowPart τ Fv (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ))
  set dvH : Fin 3 → R3 → ℂ := fun j => habHighPart τ Fv (𝓕 (∂_{habE j} v) : 𝓢(R3, ℂ))
  set aj : Fin 3 → R3 → ℂ := fun j x => ((a x j : ℝ) : ℂ)
  have haj : ∀ j, AEStronglyMeasurable (aj j) volume := fun j =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable ha)
  have hAj : ∀ j, eLpNorm (aj j) 3 volume ≤ A := fun j =>
    eLpNorm_mono (haj j) fun x => by
      simp only [aj, Complex.norm_real, Real.norm_eq_abs]
      exact PiLp.norm_apply_le (a x) j
  -- the six terms
  let T : Fin 3 → Fin 6 → R3 → ℝ≥0∞ := fun j i x =>
    match i with
    | 0 => ‖aj j x‖ₑ * ‖uL x‖ₑ * ‖dvH j x‖ₑ
    | 1 => ‖aj j x‖ₑ * ‖dvL j x‖ₑ * ‖uH x‖ₑ
    | 2 => ‖aj j x‖ₑ * ‖uH x‖ₑ * ‖dvH j x‖ₑ
    | 3 => ‖aj j x‖ₑ * ‖vL x‖ₑ * ‖duH j x‖ₑ
    | 4 => ‖aj j x‖ₑ * ‖duL j x‖ₑ * ‖vH x‖ₑ
    | 5 => ‖aj j x‖ₑ * ‖vH x‖ₑ * ‖duH j x‖ₑ
  -- pointwise
  have hpt : ∀ x, ‖fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ Fu Fv a u v x‖ₑ ≤
      ∑ j, ∑ i, T j i x := by
    intro x
    have hR : fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ Fu Fv a u v x =
        ∑ j, aj j x * ((uL x * dvH j x + uH x * dvL j x + uH x * dvH j x) +
          (vL x * duH j x + vH x * duL j x + vH x * duH j x)) := by
      rw [fderiv_mul_apply_eq_sum, habLL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← habLowPart_add_habHighPart τ Fu u x, ← habLowPart_add_habHighPart τ Fv v x,
        ← habLowPart_add_habHighPart τ Fu (∂_{habE j} u) x,
        ← habLowPart_add_habHighPart τ Fv (∂_{habE j} v) x]
      simp only [aj, uL, uH, vL, vH, duL, duH, dvL, dvH]
      ring
    rw [hR]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [Fin.sum_univ_six, T]
    rw [eNorm_mul]
    calc ‖aj j x‖ₑ * ‖(uL x * dvH j x + uH x * dvL j x + uH x * dvH j x) +
          (vL x * duH j x + vH x * duL j x + vH x * duH j x)‖ₑ
        ≤ ‖aj j x‖ₑ * ((‖uL x‖ₑ * ‖dvH j x‖ₑ + ‖dvL j x‖ₑ * ‖uH x‖ₑ + ‖uH x‖ₑ * ‖dvH j x‖ₑ) +
            (‖vL x‖ₑ * ‖duH j x‖ₑ + ‖duL j x‖ₑ * ‖vH x‖ₑ + ‖vH x‖ₑ * ‖duH j x‖ₑ)) := by
          refine mul_le_mul' le_rfl ?_
          refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            refine (eNorm_add_le _ _).trans (add_le_add ((eNorm_add_le _ _).trans
              (add_le_add ?_ ?_)) ?_) <;> simp only [eNorm_mul, le_refl, mul_comm]
      _ = _ := by ring
  -- integrate
  have hmeas : ∀ j i, AEMeasurable (T j i) volume := by
    intro j i
    have h1 := (haj j).aemeasurable.eNorm
    have hc : ∀ {f : R3 → ℂ}, Continuous f → AEMeasurable (fun x => ‖f x‖ₑ) volume :=
      fun hf => hf.measurable.eNorm.aemeasurable
    have cL := continuous_habLowPart (τ := τ)
    have cH := continuous_habHighPart (τ := τ)
    fin_cases i
    · exact (h1.mul (hc (cL Fu u))).mul (hc (cH Fv _))
    · exact (h1.mul (hc (cL Fv _))).mul (hc (cH Fu u))
    · exact (h1.mul (hc (cH Fu u))).mul (hc (cH Fv _))
    · exact (h1.mul (hc (cL Fv v))).mul (hc (cH Fu _))
    · exact (h1.mul (hc (cL Fu _))).mul (hc (cH Fv v))
    · exact (h1.mul (hc (cH Fv v))).mul (hc (cH Fu _))
  have hterm : ∀ j i, ∫⁻ x, T j i x ≤ C0 * A * su * sv := by
    intro j i
    have h3 := fun {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g) =>
      (lintegral_mul3_le (haj j) hf.aestronglyMeasurable hg.aestronglyMeasurable).trans
        (mul_le_mul' (mul_le_mul' (hAj j) le_rfl) le_rfl)
    have h80 : ENNReal.ofReal 80 ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal 80 ^ (1 / 2 : ℝ) := le_rfl
    have hc1 : L * ENNReal.ofReal 80 ^ (1 / 2 : ℝ) ≤ C0 :=
      le_add_right (mul_le_mul' (le_add_left (le_mul_of_one_le_left zero_le (by norm_num)))
        le_rfl)
    have hc2 : (C13 + L) * ENNReal.ofReal 80 ^ (1 / 2 : ℝ) ≤ C0 :=
      le_add_right (mul_le_mul' (add_le_add le_rfl (le_mul_of_one_le_left zero_le
        (by norm_num))) le_rfl)
    have hc3 : ENNReal.ofReal (5 / 4) ^ (1 / 2 : ℝ) * habKB * L ≤ C0 := le_add_left le_rfl
    fin_cases i
    · -- uL · dvH
      refine (h3 (continuous_habLowPart _ _ _) (continuous_habHighPart _ _ _)).trans ?_
      calc A * eLpNorm uL 6 volume * eLpNorm (dvH j) 2 volume
          ≤ A * (L * su) * (ENNReal.ofReal 80 ^ (1 / 2 : ℝ) * sv) :=
            mul_le_mul' (mul_le_mul' le_rfl uL6) (dvH2 j)
        _ = (L * ENNReal.ofReal 80 ^ (1 / 2 : ℝ)) * A * su * sv := by ring
        _ ≤ _ := by gcongr
    · -- dvL · uH
      refine (h3 (continuous_habLowPart _ _ _) (continuous_habHighPart _ _ _)).trans ?_
      calc A * eLpNorm (dvL j) 6 volume * eLpNorm uH 2 volume
          ≤ A * (ENNReal.ofReal (τ / 2) * habKB * L * sv) *
              (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * su) :=
            mul_le_mul' (mul_le_mul' le_rfl (dvL6 j)) uH2
        _ = (ENNReal.ofReal (τ / 2) * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * habKB * L *
              A * su * sv := by ring
        _ = (ENNReal.ofReal (5 / 4) ^ (1 / 2 : ℝ) * habKB * L) * A * su * sv := by
            rw [ofReal_half_mul_ofReal_rpow hτ]
        _ ≤ _ := by gcongr
    · -- uH · dvH
      refine (h3 (continuous_habHighPart _ _ _) (continuous_habHighPart _ _ _)).trans ?_
      calc A * eLpNorm uH 6 volume * eLpNorm (dvH j) 2 volume
          ≤ A * ((C13 + L) * su) * (ENNReal.ofReal 80 ^ (1 / 2 : ℝ) * sv) :=
            mul_le_mul' (mul_le_mul' le_rfl uH6) (dvH2 j)
        _ = ((C13 + L) * ENNReal.ofReal 80 ^ (1 / 2 : ℝ)) * A * su * sv := by ring
        _ ≤ _ := by gcongr
    · -- vL · duH
      refine (h3 (continuous_habLowPart _ _ _) (continuous_habHighPart _ _ _)).trans ?_
      calc A * eLpNorm vL 6 volume * eLpNorm (duH j) 2 volume
          ≤ A * (L * sv) * (ENNReal.ofReal 80 ^ (1 / 2 : ℝ) * su) :=
            mul_le_mul' (mul_le_mul' le_rfl vL6) (duH2 j)
        _ = (L * ENNReal.ofReal 80 ^ (1 / 2 : ℝ)) * A * su * sv := by ring
        _ ≤ _ := by gcongr
    · -- duL · vH
      refine (h3 (continuous_habLowPart _ _ _) (continuous_habHighPart _ _ _)).trans ?_
      calc A * eLpNorm (duL j) 6 volume * eLpNorm vH 2 volume
          ≤ A * (ENNReal.ofReal (τ / 2) * habKB * L * su) *
              (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * sv) :=
            mul_le_mul' (mul_le_mul' le_rfl (duL6 j)) vH2
        _ = (ENNReal.ofReal (τ / 2) * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * habKB * L *
              A * su * sv := by ring
        _ = (ENNReal.ofReal (5 / 4) ^ (1 / 2 : ℝ) * habKB * L) * A * su * sv := by
            rw [ofReal_half_mul_ofReal_rpow hτ]
        _ ≤ _ := by gcongr
    · -- vH · duH
      refine (h3 (continuous_habHighPart _ _ _) (continuous_habHighPart _ _ _)).trans ?_
      calc A * eLpNorm vH 6 volume * eLpNorm (duH j) 2 volume
          ≤ A * ((C13 + L) * sv) * (ENNReal.ofReal 80 ^ (1 / 2 : ℝ) * su) :=
            mul_le_mul' (mul_le_mul' le_rfl vH6) (duH2 j)
        _ = ((C13 + L) * ENNReal.ofReal 80 ^ (1 / 2 : ℝ)) * A * su * sv := by ring
        _ ≤ _ := by gcongr
  calc ∫⁻ x, ‖fderiv ℝ (fun y => u y * v y) x (a x) - habLL τ Fu Fv a u v x‖ₑ
      ≤ ∫⁻ x, ∑ j, ∑ i, T j i x := lintegral_mono hpt
    _ = ∑ j, ∑ i, ∫⁻ x, T j i x := by
        rw [lintegral_finsetSum' (f := fun j x => ∑ i, T j i x) _
          fun j _ => Finset.aemeasurable_fun_sum _ fun i _ => hmeas j i]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact lintegral_finsetSum' (f := fun i x => T j i x) _ fun i _ => hmeas j i
    _ ≤ ∑ _j : Fin 3, ∑ _i : Fin 6, C0 * A * su * sv :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hterm j i
    _ = 18 * C0 * A * su * sv := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
