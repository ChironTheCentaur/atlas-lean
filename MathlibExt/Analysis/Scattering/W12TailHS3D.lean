/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
public import MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
public import MathlibExt.Analysis.InnerProductSpace.HSCompact

/-!
# The tail operator `𝒰 = 𝒜 V_b^{1/2}` and its Hilbert–Schmidt bounds (RC1 positive tail, PT3a)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, §3 ("The positive tail and the inverse", paper line
1084): with `𝒰 = 𝒜 V_b^{1/2}`,

  `‖ℒ_τ 𝒰‖²_{𝔖₂} ≲_R τ^{n-2} ‖V_b‖₁`,  `‖ℋ_τ 𝒰‖ ≲ R⁻¹`  (`n = 3`).

Here, per `(a, τ)` and in Haberman's frame `F` (`d_a = -p_ζ(· + τe₂)`, `W12PartialInverseOps3D`):

* `lowCut τ R = 𝓕⁻¹ 1_{2π|ξ| ≤ Rτ} 𝓕` and `highCut τ R = 1 - lowCut τ R` on `L²(ℝ³)`; the cut is on
  `k = 2πξ`, the variable of `habSym`. `lowCut` is self-adjoint and idempotent
  (`lowCut_adjoint`, `lowCut_mul_self`).
* `tailUstar = V_b^{1/2} ∘ L_χ ∘ 𝒜` and `tailU = tailUstar†`, for a realisation `L_χ ψ = χ Φ ψ`
  of `Ẋ^{1/2}_ζ` (`HabRealise6`, only its Schwartz agreement is used) with a smooth real cut-off
  `χ`, `|χ| ≤ 1`. So `adjoint tailU = tailUstar` and `tailU tailUstar` is the `V_b` part of the
  coefficient form `formR`.
* `inner_Lχ_opA` (the key identity): `⟪θ, L_χ 𝒜 z⟫ = ⟪𝓕(χθ) |p_ζ|^{-1/2}, 𝓕 z⟫` for every
  Schwartz `θ` and every `z ∈ L²`; by density, from Schwartz agreement and Plancherel.
* `setLIntegral_lowSet_inv_le`: `∫_{2π|ξ| ≤ Rτ} |p_ζ(2πξ)|⁻¹ dξ ≤ τ · ballE R / (8π³)`.
* (a) `besselBound_tailUstar_lowCut`: `BesselBound (𝒰* ℒ_τ) (τ · ballE R/(8π³) · ∫ V_b)`, via
  `L_χ 𝒜 ℒ_τ v = χ 𝓕⁻¹(1_{low} |p_ζ|^{-1/2} 𝓕 v)` (`Lχ_opA_lowCut_ae`) and Bessel's inequality
  pointwise in `x`; `0 ≤ V_b ≤ M_b`, `V_b ∈ L¹`, `R ≥ 0`.
* (b) `isCompactOperator_tailUstar_lowCut`: `𝒰* ℒ_τ` is compact (`HSCompact`).
* (c) `norm_tailUstar_highCut_le`: `‖𝒰* ℋ_τ‖ ≤ √(2 M_b)/(R τ)` for `4 ≤ R`, `V_b ≤ M_b`.

These are the inputs `hP`/`hLP` (through `exists_proj_small_of_besselBound`) and `hH` of
`PositiveTailInverse.exists_tail_inverse` with `L = lowCut τ R`, `H = highCut τ R`, `U = tailU`.
The bridge from `tailU tailUstar` to the `V_b` part of the concrete `𝒯` is left to the
assembly (PT3b), as agreed with the trace-decay thread.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12TailHS3D

open MeasureTheory Real Set Metric FourierTransform ContinuousLinearMap
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound MathlibExt.Analysis.InnerProductSpace.HSCompact

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: the frequency cuts `ℒ_τ`, `ℋ_τ` -/

section Cut

variable (τ R : ℝ)

/-- The low frequencies `2π|ξ| ≤ Rτ`, i.e. `|k| ≤ Rτ` for `k = 2πξ`. -/
def lowSet : Set R3 := {ξ | 2 * π * ‖ξ‖ ≤ R * τ}

theorem measurableSet_lowSet : MeasurableSet (lowSet τ R) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- The indicator of `lowSet`, complex valued. -/
def lowIndFn : R3 → ℂ := (lowSet τ R).indicator 1

theorem lowIndFn_mem (ξ : R3) : lowIndFn τ R ξ = 0 ∨ lowIndFn τ R ξ = 1 := by
  unfold lowIndFn
  by_cases h : ξ ∈ lowSet τ R <;> simp [h]

theorem memLp_lowIndFn : MemLp (lowIndFn τ R) ∞ volume :=
  memLp_top_of_bound
    ((measurable_one.indicator (measurableSet_lowSet τ R)).aestronglyMeasurable) 1
    (ae_of_all _ fun ξ => by rcases lowIndFn_mem τ R ξ with h | h <;> simp [h])

/-- `1_{lowSet}` as an `L^∞` coefficient. -/
def lowInd : Lp ℂ ∞ (volume : Measure R3) := (memLp_lowIndFn τ R).toLp _

theorem coeFn_lowInd : (lowInd τ R : R3 → ℂ) =ᵐ[volume] lowIndFn τ R :=
  (memLp_lowIndFn τ R).coeFn_toLp

/-- The Fourier transform of `L²(ℝ³)` (Plancherel), as a continuous linear map. -/
def fourierL : L2 →L[ℂ] L2 :=
  (Lp.fourierTransformₗᵢ R3 ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- Its inverse. -/
def fourierInvL : L2 →L[ℂ] L2 :=
  (Lp.fourierTransformₗᵢ R3 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- **`ℒ_τ = 1_{|D| ≤ Rτ}`**: `𝓕⁻¹ 1_{2π|ξ| ≤ Rτ} 𝓕`. -/
def lowCut : L2 →L[ℂ] L2 := fourierInvL ∘L mulCoef (lowInd τ R) ∘L fourierL

/-- **`ℋ_τ = 1 - ℒ_τ`**. -/
def highCut : L2 →L[ℂ] L2 := 1 - lowCut τ R

theorem lowCut_add_highCut : lowCut τ R + highCut τ R = 1 := by
  simp [highCut]

theorem lowCut_apply (f : L2) :
    lowCut τ R f = (Lp.fourierTransformₗᵢ R3 ℂ).symm
      (mulCoef (lowInd τ R) (Lp.fourierTransformₗᵢ R3 ℂ f)) := rfl

theorem inner_mulCoef_lowInd (f g : L2) :
    ⟪mulCoef (lowInd τ R) f, g⟫_ℂ = ⟪f, mulCoef (lowInd τ R) g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCoef (lowInd τ R) f, coeFn_mulCoef (lowInd τ R) g,
    coeFn_lowInd τ R] with ξ h1 h2 h3
  rw [h1, h2, h3]
  rcases lowIndFn_mem τ R ξ with h | h <;> simp [h]

theorem mulCoef_lowInd_idem (f : L2) :
    mulCoef (lowInd τ R) (mulCoef (lowInd τ R) f) = mulCoef (lowInd τ R) f := by
  apply Lp.ext
  filter_upwards [coeFn_mulCoef (lowInd τ R) (mulCoef (lowInd τ R) f),
    coeFn_mulCoef (lowInd τ R) f, coeFn_lowInd τ R] with ξ h1 h2 h3
  rw [h1, h2, h3]
  rcases lowIndFn_mem τ R ξ with h | h <;> simp [h]

theorem inner_lowCut (f g : L2) : ⟪lowCut τ R f, g⟫_ℂ = ⟪f, lowCut τ R g⟫_ℂ := by
  set e := Lp.fourierTransformₗᵢ R3 ℂ
  rw [lowCut_apply, lowCut_apply, e.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
    inner_mulCoef_lowInd, e.inner_map_eq_flip]

/-- `ℒ_τ` is self-adjoint. -/
theorem lowCut_adjoint : adjoint (lowCut τ R) = lowCut τ R :=
  ((eq_adjoint_iff (lowCut τ R) (lowCut τ R)).mpr (inner_lowCut τ R)).symm

/-- `ℒ_τ` is idempotent. -/
theorem lowCut_mul_self : lowCut τ R * lowCut τ R = lowCut τ R := by
  ext1 f
  change lowCut τ R (lowCut τ R f) = lowCut τ R f
  rw [lowCut_apply, lowCut_apply, LinearIsometryEquiv.apply_symm_apply,
    mulCoef_lowInd_idem]

theorem highCut_adjoint : adjoint (highCut τ R) = highCut τ R := by
  rw [highCut, map_sub, lowCut_adjoint, adjoint_one]

/-- `𝓕 (ℒ_τ f) = 1_{lowSet} 𝓕 f`. -/
theorem fourier_lowCut (f : L2) :
    (Lp.fourierTransformₗᵢ R3 ℂ (lowCut τ R f) : R3 → ℂ) =ᵐ[volume]
      fun ξ => lowIndFn τ R ξ * (Lp.fourierTransformₗᵢ R3 ℂ f : R3 → ℂ) ξ := by
  rw [lowCut_apply, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [coeFn_mulCoef (lowInd τ R) (Lp.fourierTransformₗᵢ R3 ℂ f),
    coeFn_lowInd τ R] with ξ h1 h2
  rw [h1, h2]

/-- `𝓕 (ℋ_τ f) = (1 - 1_{lowSet}) 𝓕 f`. -/
theorem fourier_highCut (f : L2) :
    (Lp.fourierTransformₗᵢ R3 ℂ (highCut τ R f) : R3 → ℂ) =ᵐ[volume]
      fun ξ => (1 - lowIndFn τ R ξ) * (Lp.fourierTransformₗᵢ R3 ℂ f : R3 → ℂ) ξ := by
  have h : highCut τ R f = f - lowCut τ R f := by simp [highCut]
  rw [h, map_sub]
  filter_upwards [Lp.coeFn_sub (Lp.fourierTransformₗᵢ R3 ℂ f)
    (Lp.fourierTransformₗᵢ R3 ℂ (lowCut τ R f)), fourier_lowCut τ R f] with ξ h1 h2
  rw [h1, Pi.sub_apply, h2]
  ring

end Cut

/-! ## Section 2: the weight `|p_ζ(2πξ)|` on and off the low ball -/

section Weight

variable {τ R : ℝ} (F : HabFrame)

/-- Off the low ball, `R²τ²/2 ≤ |p_ζ(2πξ)|` (`R ≥ 4`). -/
theorem habWDot_ge_of_not_mem (hτ : 0 < τ) (hR : 4 ≤ R) {ξ : R3} (hξ : ξ ∉ lowSet τ R) :
    R ^ 2 * τ ^ 2 / 2 ≤ habWDot τ F ξ := by
  simp only [lowSet, mem_ofPred_eq, not_le] at hξ
  have hk : 4 * τ ≤ ‖freq ξ‖ := by rw [norm_freq]; nlinarith
  have h := half_norm_sq_le_norm_habSym hτ.le F hk
  rw [norm_freq] at h
  have hRτ : 0 ≤ R * τ := by positivity
  have : (R * τ) ^ 2 ≤ (2 * π * ‖ξ‖) ^ 2 := pow_le_pow_left₀ hRτ hξ.le 2
  unfold habWDot
  nlinarith

/-- **The low-ball integral** `∫_{2π|ξ| ≤ Rτ} |p_ζ(2πξ)|⁻¹ dξ ≤ τ · ballE R / (8π³)`. -/
theorem setLIntegral_lowSet_inv_le (hτ : 0 < τ) (hR : 0 ≤ R) :
    ∫⁻ ξ in lowSet τ R, (ENNReal.ofReal (habWDot τ F ξ))⁻¹ ≤
      ENNReal.ofReal (τ * ballE R / (8 * π ^ 3)) := by
  set s : ℝ := τ / (2 * π) with hs
  have hs0 : 0 < s := by positivity
  set f : R3 → ℝ≥0∞ := (lowSet τ R).indicator fun ξ => (ENNReal.ofReal (habWDot τ F ξ))⁻¹
  have hfm : Measurable f :=
    ((continuous_habWDot τ F).measurable.ennreal_ofReal.inv).indicator (measurableSet_lowSet τ R)
  rw [← lintegral_indicator (measurableSet_lowSet τ R), lintegral_comp_smul_R3' f hfm hs0]
  have hpt : ∀ y : R3, f (s • y) =
      (closedBall (0 : R3) R).indicator
        (fun y => (ENNReal.ofReal (τ ^ 2))⁻¹ * (‖habSym 1 F y‖ₑ)⁻¹) y := by
    intro y
    have hfr : freq (s • y) = τ • y := by
      rw [freq, smul_smul, hs]; congr 1; field_simp
    have hmem : s • y ∈ lowSet τ R ↔ y ∈ closedBall (0 : R3) R := by
      simp only [lowSet, mem_ofPred_eq, mem_closedBall, dist_zero_right, norm_smul,
        hs]
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ τ / (2 * π)),
        show 2 * π * (τ / (2 * π) * ‖y‖) = τ * ‖y‖ by field_simp, mul_comm R τ]
      exact mul_le_mul_iff_right₀ hτ
    by_cases hy : y ∈ closedBall (0 : R3) R
    · rw [Set.indicator_of_mem hy, show f (s • y) = _ from Set.indicator_of_mem (hmem.mpr hy) _]
      simp only [habWDot, hfr, ofReal_norm]
      exact enorm_habSym_inv_smul hτ F y
    · rw [Set.indicator_of_notMem hy,
        show f (s • y) = _ from Set.indicator_of_notMem (fun h => hy (hmem.mp h)) _]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')]
  have hb := setLIntegral_inv_habSym_shift_le F hR 0
  simp only [sub_zero] at hb
  calc ENNReal.ofReal (s ^ 3) * ((ENNReal.ofReal (τ ^ 2))⁻¹ *
        ∫⁻ y in closedBall (0 : R3) R, (‖habSym 1 F y‖ₑ)⁻¹)
      ≤ ENNReal.ofReal (s ^ 3) * ((ENNReal.ofReal (τ ^ 2))⁻¹ * ENNReal.ofReal (ballE R)) := by
        gcongr; exact hb
    _ = ENNReal.ofReal (τ * ballE R / (8 * π ^ 3)) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hs]; field_simp; ring

theorem setLIntegral_lowSet_inv_lt_top (hτ : 0 < τ) (hR : 0 ≤ R) :
    ∫⁻ ξ in lowSet τ R, (ENNReal.ofReal (habWDot τ F ξ))⁻¹ < ⊤ :=
  (setLIntegral_lowSet_inv_le F hτ hR).trans_lt ENNReal.ofReal_lt_top

/-- `‖W^{-1/2}‖ₑ² = W⁻¹` where `W > 0`. -/
theorem enorm_wInvSqrt_sq {W : R3 → ℝ} {ξ : R3} (h : 0 < W ξ) :
    ‖wInvSqrt W ξ‖ₑ ^ 2 = (ENNReal.ofReal (W ξ))⁻¹ := by
  have h1 := ofReal_mul_enorm_wInvSqrt_sq (W := W) h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)

theorem conj_wInvSqrt (W : R3 → ℝ) (ξ : R3) : conj (wInvSqrt W ξ) = wInvSqrt W ξ := by
  simp [wInvSqrt]

/-- **The dual element.** For a Schwartz `g`, `g |p_ζ(2πξ)|^{-1/2} ∈ L²(dξ)` (`τ > 0`): bounded
on the low ball where `|p_ζ|⁻¹` is integrable, and `|p_ζ| ≥ 8τ²` off it. -/
theorem memLp_mul_wInvSqrt_schwartz (hτ : 0 < τ) (g : 𝓢(R3, ℂ)) :
    MemLp (fun ξ => g ξ * wInvSqrt (habWDot τ F) ξ) 2 volume := by
  have hWm := (continuous_habWDot τ F).measurable
  have hm : AEStronglyMeasurable (fun ξ => g ξ * wInvSqrt (habWDot τ F) ξ) volume :=
    g.continuous.aestronglyMeasurable.mul (measurable_wInvSqrt hWm).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_two_eq_lintegral hm]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt ?_)
  set C : ℝ := SchwartzMap.seminorm ℂ 0 0 g
  have hgC : ∀ ξ, ‖g ξ‖ₑ ≤ ENNReal.ofReal C := fun ξ => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (g.norm_le_seminorm ℂ ξ)
  have hpt : ∀ᵐ ξ ∂volume, ‖g ξ * wInvSqrt (habWDot τ F) ξ‖ₑ ^ 2 ≤
      (lowSet τ 4).indicator (fun ξ => ENNReal.ofReal C ^ 2 *
        (ENNReal.ofReal (habWDot τ F ξ))⁻¹) ξ +
      (ENNReal.ofReal (8 * τ ^ 2))⁻¹ * ‖g ξ‖ₑ ^ 2 := by
    filter_upwards [habWDot_pos_ae hτ.ne' F] with ξ hξ
    rw [eNorm_mul, mul_pow, enorm_wInvSqrt_sq hξ]
    by_cases hl : ξ ∈ lowSet τ 4
    · rw [Set.indicator_of_mem hl]
      refine le_add_right ?_
      gcongr; exact hgC ξ
    · rw [Set.indicator_of_notMem hl, zero_add, mul_comm (‖g ξ‖ₑ ^ 2)]
      have h := habWDot_ge_of_not_mem F hτ le_rfl hl
      exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by nlinarith))) _
  refine (lintegral_mono_ae hpt).trans_lt ?_
  have hmi : Measurable ((lowSet τ 4).indicator (fun ξ => ENNReal.ofReal C ^ 2 *
      (ENNReal.ofReal (habWDot τ F ξ))⁻¹)) :=
    (measurable_const.mul hWm.ennreal_ofReal.inv).indicator (measurableSet_lowSet τ 4)
  rw [lintegral_add_left hmi, lintegral_indicator (measurableSet_lowSet τ 4),
    lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp [hτ.ne'])]
  have hg2 : ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 < ⊤ := by
    have := (g.memLp 2 (volume : Measure R3)).eLpNorm_lt_top
    rw [eLpNorm_two_eq_lintegral g.continuous.aestronglyMeasurable] at this
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp this
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp)
    (setLIntegral_lowSet_inv_lt_top F hτ (by norm_num)), ENNReal.mul_lt_top ?_ hg2⟩
  exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))

end Weight

/-! ## Section 3: the tail operator `𝒰` and the key identity -/

section Tail

variable {τ : ℝ} {F : HabFrame}

theorem fourier_eq_lie (z : L2) : (𝓕 z : L2) = Lp.fourierTransformₗᵢ R3 ℂ z := rfl

/-- `√V_b`, complex valued. -/
def sqrtFn (Vb : R3 → ℝ) : R3 → ℂ := fun x => ((√(Vb x) : ℝ) : ℂ)

theorem memLp_sqrtFn {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) :
    MemLp (sqrtFn Vb) ∞ volume :=
  memLp_top_of_bound ((Complex.measurable_ofReal.comp hVm.sqrt).aestronglyMeasurable) (√Mb)
    (ae_of_all _ fun x => by
      simp only [sqrtFn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hVM x))

/-- `√V_b` as an `L^∞` coefficient (`V_b ≤ M_b`). -/
def sqrtCoef {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) :
    Lp ℂ ∞ (volume : Measure R3) :=
  (memLp_sqrtFn hVm hVM).toLp _

theorem coeFn_sqrtCoef {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) :
    (sqrtCoef hVm hVM : R3 → ℂ) =ᵐ[volume] sqrtFn Vb :=
  (memLp_sqrtFn hVm hVM).coeFn_toLp

/-- **`𝒰* = c ∘ L_χ ∘ 𝒜`** for an `L^∞` coefficient `c` (in use `c = √V_b`, `sqrtCoef`) and a
realisation map `L_χ : Ẋ^{1/2}_ζ → L²`, `L_χ ψ = χ Φ ψ`. -/
def tailUstar (hτ : τ ≠ 0) (F : HabFrame) (Lχ : HabXDotSp τ F →L[ℂ] L2)
    (c : Lp ℂ ∞ (volume : Measure R3)) : L2 →L[ℂ] L2 :=
  mulCoef c ∘L Lχ ∘L (opA hτ F).toContinuousLinearEquiv.toContinuousLinearMap

/-- **`𝒰 = 𝒜 V_b^{1/2}`**, the adjoint of `tailUstar`. -/
def tailU (hτ : τ ≠ 0) (F : HabFrame) (Lχ : HabXDotSp τ F →L[ℂ] L2)
    (c : Lp ℂ ∞ (volume : Measure R3)) : L2 →L[ℂ] L2 :=
  adjoint (tailUstar hτ F Lχ c)

theorem adjoint_tailU (hτ : τ ≠ 0) (F : HabFrame) (Lχ : HabXDotSp τ F →L[ℂ] L2)
    (c : Lp ℂ ∞ (volume : Measure R3)) : adjoint (tailU hτ F Lχ c) = tailUstar hτ F Lχ c :=
  adjoint_adjoint _

theorem tailUstar_apply (hτ : τ ≠ 0) (F : HabFrame) (Lχ : HabXDotSp τ F →L[ℂ] L2)
    (c : Lp ℂ ∞ (volume : Measure R3)) (z : L2) :
    tailUstar hτ F Lχ c z = mulCoef c (Lχ (opA hτ F z)) := rfl

/-- `⟪w, 𝒰 𝒰* z⟫ = ⟪𝒰* w, 𝒰* z⟫`: `𝒰 𝒰*` is the form `∫ conj(χΦ𝒜w) V_b (χΦ𝒜z)`. -/
theorem inner_tailU_tailUstar (hτ : τ ≠ 0) (F : HabFrame) (Lχ : HabXDotSp τ F →L[ℂ] L2)
    (c : Lp ℂ ∞ (volume : Measure R3)) (w z : L2) :
    ⟪w, tailU hτ F Lχ c (tailUstar hτ F Lχ c z)⟫_ℂ =
      ⟪tailUstar hτ F Lχ c w, tailUstar hτ F Lχ c z⟫_ℂ :=
  adjoint_inner_right _ _ _

/-- The Schwartz function `χ θ` for a smooth compactly supported real cut-off `χ`. -/
def cutSchwartz {χ : R3 → ℝ} (_hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (_hχc : HasCompactSupport χ) (θ : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ χ θ

theorem cutSchwartz_apply {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (θ : 𝓢(R3, ℂ)) (x : R3) : cutSchwartz hχ hχc θ x = (χ x : ℂ) * θ x := by
  rw [cutSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hχc.hasTemperateGrowth hχ),
    Complex.real_smul]

/-- The dual element `𝓕(χθ) |p_ζ(2πξ)|^{-1/2} ∈ L²(dξ)`. -/
def dualElem (hτ : 0 < τ) (F : HabFrame) {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (θ : 𝓢(R3, ℂ)) : L2 :=
  (memLp_mul_wInvSqrt_schwartz F hτ (𝓕 (cutSchwartz hχ hχc θ))).toLp _

theorem coeFn_dualElem (hτ : 0 < τ) (F : HabFrame) {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) (θ : 𝓢(R3, ℂ)) :
    (dualElem hτ F hχ hχc θ : R3 → ℂ) =ᵐ[volume]
      fun ξ => (𝓕 (cutSchwartz hχ hχc θ) : 𝓢(R3, ℂ)) ξ * wInvSqrt (habWDot τ F) ξ :=
  (memLp_mul_wInvSqrt_schwartz F hτ _).coeFn_toLp

theorem volume_ac_habMuDot (hτ : τ ≠ 0) (F : HabFrame) :
    (volume : Measure R3) ≪ habMuDot τ F :=
  withDensity_absolutelyContinuous' (continuous_habWDot τ F).measurable.ennreal_ofReal.aemeasurable
    (by filter_upwards [habWDot_pos_ae hτ F] with ξ h; simpa using h)

/-- **The key identity.** For a realisation `L_χ ψ = χ Φ ψ` that agrees with Schwartz functions,
`⟪θ, L_χ 𝒜 z⟫ = ⟪𝓕(χθ) |p_ζ|^{-1/2}, 𝓕 z⟫` for every Schwartz `θ` and every `z ∈ L²`. -/
theorem inner_Lχ_opA (hτ : 0 < τ) {Φ : HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    (θ : 𝓢(R3, ℂ)) (z : L2) :
    ⟪θ.toLp 2, Lχ (opA hτ.ne' F z)⟫_ℂ = ⟪dualElem hτ F hχ hχc θ, 𝓕 z⟫_ℂ := by
  set e := opA hτ.ne' F
  set G := dualElem hτ F hχ hχc θ
  set w := cutSchwartz hχ hχc θ
  have hd : DenseRange (fun u : 𝓢(R3, ℂ) => e.symm (habEmbedDot τ F u)) :=
    e.symm.surjective.denseRange.comp (denseRange_habEmbedDot τ F) e.symm.continuous
  have h1 : Continuous fun z : L2 => ⟪θ.toLp 2, Lχ (e z)⟫_ℂ :=
    continuous_const.inner (Lχ.continuous.comp e.continuous)
  have h2 : Continuous fun z : L2 => ⟪G, (𝓕 z : L2)⟫_ℂ :=
    continuous_const.inner (Lp.fourierTransformₗᵢ R3 ℂ).continuous
  refine congrFun (hd.equalizer h1 h2 (funext fun u => ?_)) z
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hl : ⟪θ.toLp 2, Lχ (habEmbedDot τ F u)⟫_ℂ = ∫ x, conj (θ x) * ((χ x : ℂ) * u x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [θ.coeFn_toLp 2 volume, hL (habEmbedDot τ F u), hΦ u] with x a b c
    rw [a, b, c, RCLike.inner_apply']
  set z0 := e.symm (habEmbedDot τ F u)
  have hz : ∀ᵐ ξ ∂volume,
      (𝓕 z0 : L2) ξ * wInvSqrt (habWDot τ F) ξ = (𝓕 u : 𝓢(R3, ℂ)) ξ := by
    have k1 := coeFn_opA hτ.ne' F z0
    rw [show opA hτ.ne' F z0 = habEmbedDot τ F u from e.apply_symm_apply _] at k1
    have k2 : (habEmbedDot τ F u : R3 → ℂ) =ᵐ[habMuDot τ F] ⇑(𝓕 u : 𝓢(R3, ℂ)) :=
      SchwartzMap.coeFn_toLp _ 2 _
    exact (volume_ac_habMuDot hτ.ne' F).ae_le (k1.symm.trans k2)
  have hr : ⟪G, (𝓕 z0 : L2)⟫_ℂ = ∫ ξ, conj ((𝓕 w : 𝓢(R3, ℂ)) ξ) * (𝓕 u : 𝓢(R3, ℂ)) ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualElem hτ F hχ hχc θ, hz] with ξ a b
    rw [a, ← b, RCLike.inner_apply', map_mul, conj_wInvSqrt]
    ring
  rw [hl, hr]
  have hp := SchwartzMap.integral_inner_fourier_fourier w u
  simp only [RCLike.inner_apply'] at hp
  rw [hp]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [w, cutSchwartz_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Testing against Schwartz functions computes the norm. -/
theorem norm_le_of_inner_schwartz {f : L2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ θ : 𝓢(R3, ℂ), ‖⟪θ.toLp 2, f⟫_ℂ‖ ≤ c * ‖θ.toLp 2 (volume : Measure R3)‖) :
    ‖f‖ ≤ c := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hall : ∀ g : L2, ‖⟪g, f⟫_ℂ‖ ≤ c * ‖g‖ := by
    intro g
    refine hd.induction_on g (isClosed_le (by fun_prop) (by fun_prop)) fun θ => ?_
    simpa using h θ
  have hf := hall f
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at hf
  simp only [RCLike.norm_ofReal, abs_norm] at hf
  nlinarith [norm_nonneg f]

end Tail

/-! ## Section 4: (c) the high-frequency bound `‖𝒰* ℋ_τ‖ ≤ √(2 M_b)/(Rτ)` -/

section High

variable {τ R : ℝ} {F : HabFrame}

/-- `|p_ζ(2πξ)|^{-1/2} ≤ √2/(Rτ)` off the low ball (`R ≥ 4`). -/
theorem norm_wInvSqrt_le (hτ : 0 < τ) (hR : 4 ≤ R) {ξ : R3} (hξ : ξ ∉ lowSet τ R) :
    ‖wInvSqrt (habWDot τ F) ξ‖ ≤ √2 / (R * τ) := by
  have h := habWDot_ge_of_not_mem F hτ hR hξ
  have hRτ : 0 < R * τ := by positivity
  have hpos : 0 < R ^ 2 * τ ^ 2 / 2 := by positivity
  have hW : 0 < habWDot τ F ξ := lt_of_lt_of_le hpos h
  rw [wInvSqrt, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hW.le _),
    Real.rpow_neg hW.le, ← Real.sqrt_eq_rpow,
    inv_le_comm₀ (Real.sqrt_pos.mpr hW) (by positivity), inv_div]
  have he : R * τ / √2 = √(R ^ 2 * τ ^ 2 / 2) := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), show R ^ 2 * τ ^ 2 = (R * τ) ^ 2 by ring,
      Real.sqrt_sq hRτ.le]
  rw [he]
  exact Real.sqrt_le_sqrt h

/-- **(c) `‖ℋ_τ 𝒰‖ ≲ R⁻¹`**: `‖𝒰* ℋ_τ‖ ≤ √(2 M_b)/(Rτ)` for `R ≥ 4`, `0 ≤ V_b ≤ M_b`, and a
smooth compactly supported cut-off `|χ| ≤ 1` (from `‖ℋ_τ 𝒜‖ ≤ √2/(Rτ)` and `‖√V_b‖_∞ ≤ √M_b`). -/
theorem norm_tailUstar_highCut_le (hτ : 0 < τ) (hR : 4 ≤ R) {Φ : HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) :
    ‖adjoint (tailU hτ.ne' F Lχ (sqrtCoef hVm hVM)) ∘L highCut τ R‖ ≤
      √(2 * Mb) / (R * τ) := by
  have hRτ : 0 < R * τ := by positivity
  rw [adjoint_tailU]
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  rw [comp_apply, tailUstar_apply]
  set f := Lχ (opA hτ.ne' F (highCut τ R z))
  have hf : ‖f‖ ≤ √2 / (R * τ) * ‖z‖ := by
    refine norm_le_of_inner_schwartz (by positivity) fun θ => ?_
    rw [inner_Lχ_opA hτ hΦ hχ hχc hL θ]
    set G := dualElem hτ F hχ hχc θ
    set m := mulCoef (lowInd τ R)
    have hFH : (𝓕 (highCut τ R z) : L2) = 𝓕 z - m (𝓕 z) := by
      have hz : highCut τ R z = z - lowCut τ R z := by simp [highCut]
      rw [fourier_eq_lie, fourier_eq_lie, hz, map_sub, lowCut_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hG : ⟪G, (𝓕 (highCut τ R z) : L2)⟫_ℂ = ⟪G - m G, (𝓕 z : L2)⟫_ℂ := by
      rw [hFH, inner_sub_right, inner_sub_left, inner_mulCoef_lowInd]
    rw [hG]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [Lp.norm_fourier_eq]
    set w := cutSchwartz hχ hχc θ
    have hw : ‖w.toLp 2 (volume : Measure R3)‖ ≤ ‖θ.toLp 2 (volume : Measure R3)‖ := by
      refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans (by rw [one_mul])
      filter_upwards [w.coeFn_toLp 2 volume, θ.coeFn_toLp 2 volume] with x a b
      rw [a, b, cutSchwartz_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
    have hFw : ‖(𝓕 w : 𝓢(R3, ℂ)).toLp 2 (volume : Measure R3)‖ =
        ‖w.toLp 2 (volume : Measure R3)‖ := by
      rw [← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]
    have hGm : ‖G - m G‖ ≤ √2 / (R * τ) * ‖(𝓕 w : 𝓢(R3, ℂ)).toLp 2 (volume : Measure R3)‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub G (m G), coeFn_mulCoef (lowInd τ R) G, coeFn_lowInd τ R,
        coeFn_dualElem hτ F hχ hχc θ, SchwartzMap.coeFn_toLp (𝓕 w) 2 volume] with ξ a b c d e
      rw [a, Pi.sub_apply, b, c, d, e]
      by_cases hl : ξ ∈ lowSet τ R
      · simp only [lowIndFn, Set.indicator_of_mem hl, Pi.one_apply, one_mul, sub_self,
          norm_zero]
        positivity
      · simp only [lowIndFn, Set.indicator_of_notMem hl, zero_mul, sub_zero, norm_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_wInvSqrt_le hτ hR hl) (norm_nonneg _)
    rw [hFw] at hGm
    calc ‖G - m G‖ * ‖z‖ ≤ (√2 / (R * τ) * ‖θ.toLp 2 (volume : Measure R3)‖) * ‖z‖ := by
          gcongr
          exact hGm.trans (by gcongr)
      _ = √2 / (R * τ) * ‖z‖ * ‖θ.toLp 2 (volume : Measure R3)‖ := by ring
  have h2 : ‖mulCoef (sqrtCoef hVm hVM) f‖ ≤ √Mb * ‖f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_mulCoef (sqrtCoef hVm hVM) f, coeFn_sqrtCoef hVm hVM] with x a b
    rw [a, b, norm_mul, sqrtFn, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hVM x)) (norm_nonneg _)
  calc ‖mulCoef (sqrtCoef hVm hVM) f‖ ≤ √Mb * ‖f‖ := h2
    _ ≤ √Mb * (√2 / (R * τ) * ‖z‖) := by gcongr
    _ = √(2 * Mb) / (R * τ) * ‖z‖ := by rw [Real.sqrt_mul (by norm_num)]; ring

end High

/-! ## Section 5: (a) the Bessel bound for `𝒰* ℒ_τ` and (b) compactness -/

section Low

variable {τ R : ℝ} {F : HabFrame}

/-- The low-frequency kernel `1_{lowSet} |p_ζ(2πξ)|^{-1/2}`. -/
def kLow (τ R : ℝ) (F : HabFrame) (ξ : R3) : ℂ := lowIndFn τ R ξ * wInvSqrt (habWDot τ F) ξ

theorem measurable_kLow (τ R : ℝ) (F : HabFrame) : Measurable (kLow τ R F) :=
  (measurable_one.indicator (measurableSet_lowSet τ R)).mul
    (measurable_wInvSqrt (continuous_habWDot τ F).measurable)

theorem lintegral_kLow_sq (hτ : 0 < τ) :
    ∫⁻ ξ, ‖kLow τ R F ξ‖ₑ ^ 2 = ∫⁻ ξ in lowSet τ R, (ENNReal.ofReal (habWDot τ F ξ))⁻¹ := by
  rw [← lintegral_indicator (measurableSet_lowSet τ R)]
  refine lintegral_congr_ae ?_
  filter_upwards [habWDot_pos_ae hτ.ne' F] with ξ hξ
  by_cases hl : ξ ∈ lowSet τ R
  · rw [Set.indicator_of_mem hl, kLow, lowIndFn, Set.indicator_of_mem hl, Pi.one_apply, one_mul,
      enorm_wInvSqrt_sq hξ]
  · rw [Set.indicator_of_notMem hl, kLow, lowIndFn, Set.indicator_of_notMem hl, zero_mul]
    simp

theorem memLp_kLow (hτ : 0 < τ) (hR : 0 ≤ R) : MemLp (kLow τ R F) 2 volume := by
  have hm := (measurable_kLow τ R F).aestronglyMeasurable (μ := volume)
  rw [memLp_iff, eLpNorm_two_eq_lintegral hm, lintegral_kLow_sq hτ]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (setLIntegral_lowSet_inv_lt_top F hτ hR).ne

/-- `‖k_low‖²_{L²} ≤ τ · ballE R / (8π³)`. -/
theorem norm_kLow_sq_le (hτ : 0 < τ) (hR : 0 ≤ R) :
    ‖(memLp_kLow (F := F) hτ hR).toLp _‖ ^ 2 ≤ τ * ballE R / (8 * π ^ 3) := by
  have hm := (measurable_kLow τ R F).aestronglyMeasurable (μ := volume)
  rw [Lp.norm_toLp, eLpNorm_two_eq_lintegral hm, lintegral_kLow_sq hτ]
  have hb := setLIntegral_lowSet_inv_le F hτ hR
  have hfin := setLIntegral_lowSet_inv_lt_top F hτ hR
  set I := ∫⁻ ξ in lowSet τ R, (ENNReal.ofReal (habWDot τ F ξ))⁻¹
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  calc I.toReal ≤ (ENNReal.ofReal (τ * ballE R / (8 * π ^ 3))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    _ = τ * ballE R / (8 * π ^ 3) := ENNReal.toReal_ofReal (by unfold ballE; positivity)

theorem conj_fourierChar_neg (t : ℝ) :
    conj ((Real.fourierChar (-t) : Circle) : ℂ) = (Real.fourierChar t : ℂ) := by
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]

/-- **Fubini.** `∫ conj(𝓕 w) a = ∫ conj(w) 𝓕⁻¹ a` for Schwartz `w` and integrable `a`. -/
theorem integral_conj_fourier_mul {a : R3 → ℂ} (ha : Integrable a) (w : 𝓢(R3, ℂ)) :
    ∫ ξ, conj ((𝓕 w : 𝓢(R3, ℂ)) ξ) * a ξ = ∫ x, conj (w x) * 𝓕⁻ a x := by
  have hF : Integrable (Function.uncurry fun (ξ : R3) (x : R3) =>
      (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * conj (w x) * a ξ) (volume.prod volume) := by
    refine Integrable.mono' (g := fun z : R3 × R3 => ‖a z.1‖ * ‖w z.2‖)
      (ha.norm.mul_prod (w.integrable (μ := volume)).norm) ?_ (ae_of_all _ fun p => ?_)
    · refine ((Continuous.aestronglyMeasurable ?_).mul ?_).mul ha.aestronglyMeasurable.comp_fst
      · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_snd.prodMk continuous_fst))))
      · exact (Complex.continuous_conj.comp w.continuous).aestronglyMeasurable.comp_snd
    · simp only [Function.uncurry, norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]
      apply le_of_eq; ring
  have h1 : ∀ ξ, conj ((𝓕 w : 𝓢(R3, ℂ)) ξ) = ∫ x, (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * conj (w x) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
    congr 1; funext x
    change conj (((Real.fourierChar (-⟪x, ξ⟫_ℝ) : Circle) : ℂ) * w x) = _
    rw [map_mul, conj_fourierChar_neg]
  simp_rw [h1, ← integral_mul_const]
  rw [integral_integral_swap hF]
  congr 1; funext x
  rw [fourierInv_eq, ← integral_const_mul]
  congr 1; funext ξ
  change _ = conj (w x) * (((Real.fourierChar ⟪ξ, x⟫_ℝ : Circle) : ℂ) * a ξ)
  rw [real_inner_comm]
  ring

/-- `a_v = k_low 𝓕 v ∈ L¹`. -/
theorem integrable_kLow_mul (hτ : 0 < τ) (hR : 0 ≤ R) (v : L2) :
    Integrable (fun ξ => kLow τ R F ξ * (𝓕 v : L2) ξ) :=
  (memLp_kLow hτ hR).integrable_mul (Lp.memLp (𝓕 v : L2))

/-- **The low-frequency realisation.** `L_χ 𝒜 ℒ_τ v = χ 𝓕⁻¹(k_low 𝓕 v)` a.e. -/
theorem Lχ_opA_lowCut_ae (hτ : 0 < τ) (hR : 0 ≤ R) {Φ : HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    (v : L2) :
    (Lχ (opA hτ.ne' F (lowCut τ R v)) : R3 → ℂ) =ᵐ[volume]
      fun x => (χ x : ℂ) * 𝓕⁻ (fun ξ => kLow τ R F ξ * (𝓕 v : L2) ξ) x := by
  set a := fun ξ => kLow τ R F ξ * (𝓕 v : L2) ξ
  have ha : Integrable a := integrable_kLow_mul hτ hR v
  have hcont : Continuous (𝓕⁻ a) := by
    have : 𝓕⁻ a = fun x => 𝓕 a (-x) := funext fun x => fourierInv_eq_fourier_neg a x
    rw [this]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ha).comp continuous_neg
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Complex.continuous_ofReal.comp hχ.continuous).mul hcont).locallyIntegrable ?_
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  set θ : 𝓢(R3, ℂ) := hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hθ : ∀ x, θ x = (g x : ℂ) := fun x => rfl
  have hl : ∫ x, g x • (Lχ (opA hτ.ne' F (lowCut τ R v)) : R3 → ℂ) x =
      ⟪θ.toLp 2, Lχ (opA hτ.ne' F (lowCut τ R v))⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [θ.coeFn_toLp 2 volume] with x hx
    rw [hx, hθ, RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]
  rw [hl, inner_Lχ_opA hτ hΦ hχ hχc hL θ]
  rw [L2.inner_def]
  have hr : ∫ ξ, ⟪(dualElem hτ F hχ hχc θ : R3 → ℂ) ξ, (𝓕 (lowCut τ R v) : L2) ξ⟫_ℂ =
      ∫ ξ, conj ((𝓕 (cutSchwartz hχ hχc θ) : 𝓢(R3, ℂ)) ξ) * a ξ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualElem hτ F hχ hχc θ, fourier_lowCut τ R v] with ξ h1 h2
    rw [h1, fourier_eq_lie, h2, RCLike.inner_apply', map_mul, conj_wInvSqrt]
    simp only [a, kLow, fourier_eq_lie]
    ring
  rw [hr, integral_conj_fourier_mul ha]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change conj (cutSchwartz hχ hχc θ x) * 𝓕⁻ a x = g x • ((χ x : ℂ) * 𝓕⁻ a x)
  rw [cutSchwartz_apply, hθ, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.real_smul]
  ring

set_option maxHeartbeats 1000000 in
/-- **(a) `‖ℒ_τ 𝒰‖²_{𝔖₂} ≲_R τ ‖V_b‖₁`**: a Bessel bound for `𝒰* ℒ_τ` with
`M = τ · ballE R/(8π³) · ∫ V_b`, `ballE R = 2(16R³ + 3π²)` (`n = 3`). -/
theorem besselBound_tailUstar_lowCut (hτ : 0 < τ) (hR : 0 ≤ R) {Φ : HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVi : Integrable Vb) :
    BesselBound (adjoint (tailU hτ.ne' F Lχ (sqrtCoef hVm hVM)) ∘L lowCut τ R)
      (τ * ballE R / (8 * π ^ 3) * ∫ x, Vb x) := by
  intro n v hv
  rw [adjoint_tailU]
  set K := (memLp_kLow (F := F) hτ hR).toLp _
  set I := τ * ballE R / (8 * π ^ 3)
  have hK : ‖K‖ ^ 2 ≤ I := norm_kLow_sq_le hτ hR
  set E : Fin n → R3 → ℂ := fun j => 𝓕⁻ (fun ξ => kLow τ R F ξ * (𝓕 (v j) : L2) ξ)
  -- pointwise Bessel: `∑ⱼ |Eⱼ(x)|² ≤ ‖K‖²`
  have hFv : Orthonormal ℂ (fun j => (𝓕 (v j) : L2)) :=
    hv.comp_linearIsometryEquiv (Lp.fourierTransformₗᵢ R3 ℂ)
  have hpt : ∀ x, ∑ j, ‖E j x‖ ^ 2 ≤ ‖K‖ ^ 2 := by
    intro x
    have hmx : MemLp (fun ξ => (Real.fourierChar (-⟪ξ, x⟫_ℝ) : ℂ) * kLow τ R F ξ) 2 volume := by
      refine (memLp_kLow (F := F) hτ hR).of_le_mul (c := 1) ?_ (ae_of_all _ fun ξ => ?_)
      · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).aestronglyMeasurable).mul
          (measurable_kLow τ R F).aestronglyMeasurable
      · rw [norm_mul, Circle.norm_coe, one_mul]
    set Kx := hmx.toLp _
    have hKx : ‖Kx‖ = ‖K‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      refine eLpNorm_congr_norm_ae hmx.aestronglyMeasurable (memLp_kLow (F := F) hτ hR).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      rw [norm_mul, Circle.norm_coe, one_mul]
    have hE : ∀ j, E j x = ⟪Kx, (𝓕 (v j) : L2)⟫_ℂ := by
      intro j
      show 𝓕⁻ (fun ξ => kLow τ R F ξ * (𝓕 (v j) : L2) ξ) x = _
      rw [L2.inner_def, fourierInv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hmx.coeFn_toLp] with ξ hξ
      change ((Real.fourierChar ⟪ξ, x⟫_ℝ : Circle) : ℂ) * _ = _
      rw [hξ, RCLike.inner_apply', map_mul, conj_fourierChar_neg]
      simp only [kLow, map_mul, conj_wInvSqrt]
      have : conj (lowIndFn τ R ξ) = lowIndFn τ R ξ := by
        rcases lowIndFn_mem τ R ξ with h | h <;> simp [h]
      rw [this]; ring
    have hb := Orthonormal.sum_inner_products_le Kx hFv (s := Finset.univ)
    calc ∑ j, ‖E j x‖ ^ 2 = ∑ j, ‖⟪Kx, (𝓕 (v j) : L2)⟫_ℂ‖ ^ 2 := by simp only [hE]
      _ = ∑ j, ‖⟪(𝓕 (v j) : L2), Kx⟫_ℂ‖ ^ 2 := by simp only [norm_inner_symm]
      _ ≤ ‖Kx‖ ^ 2 := hb
      _ = ‖K‖ ^ 2 := by rw [hKx]
  -- the operators
  set c := sqrtCoef hVm hVM
  have hj : ∀ j, ∀ᵐ x ∂volume, ‖(mulCoef c (Lχ (opA hτ.ne' F (lowCut τ R (v j)))) : R3 → ℂ) x‖ ^ 2
      ≤ Vb x * ‖E j x‖ ^ 2 := by
    intro j
    filter_upwards [coeFn_mulCoef c (Lχ (opA hτ.ne' F (lowCut τ R (v j)))), coeFn_sqrtCoef hVm hVM,
      Lχ_opA_lowCut_ae hτ hR hΦ hχ hχc hL (v j)] with x a b d
    rw [a, b, d, sqrtFn, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, mul_pow, mul_pow,
      Real.sq_sqrt (hV0 x)]
    have h1 : |χ x| ^ 2 ≤ 1 := by
      have := abs_le.mp (hχ1 x); rw [sq_abs]; nlinarith
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) h1) (hV0 x)
  have hI : 0 ≤ I := by unfold I ballE; positivity
  have hsq : ∀ f : L2, ‖f‖ ^ 2 = (∫⁻ x, ‖(f : R3 → ℂ) x‖ₑ ^ 2).toReal := by
    intro f
    rw [Lp.norm_def, eLpNorm_two_eq_lintegral (Lp.aestronglyMeasurable f), ← ENNReal.toReal_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  have hfin : ∀ f : L2, ∫⁻ x, ‖(f : R3 → ℂ) x‖ₑ ^ 2 ≠ ⊤ := by
    intro f
    have := Lp.eLpNorm_lt_top f
    rw [eLpNorm_two_eq_lintegral (Lp.aestronglyMeasurable f)] at this
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp this).ne
  set f : Fin n → L2 := fun j => mulCoef c (Lχ (opA hτ.ne' F (lowCut τ R (v j))))
  change ∑ j, ‖f j‖ ^ 2 ≤ _
  simp only [hsq]
  rw [← ENNReal.toReal_sum (fun j _ => hfin (f j)), ← lintegral_finsetSum' _
    (fun j _ => ((Lp.aestronglyMeasurable (f j)).eNorm).pow_const 2)]
  have hall : ∀ᵐ x ∂volume, ∀ j, ‖(f j : R3 → ℂ) x‖ ^ 2 ≤ Vb x * ‖E j x‖ ^ 2 :=
    ae_all_iff.mpr hj
  have hpt2 : ∀ᵐ x ∂volume, ∑ j, ‖(f j : R3 → ℂ) x‖ₑ ^ 2 ≤ ENNReal.ofReal (Vb x * I) := by
    filter_upwards [hall] with x hx
    have he : ∑ j, ‖(f j : R3 → ℂ) x‖ₑ ^ 2 = ENNReal.ofReal (∑ j, ‖(f j : R3 → ℂ) x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [he]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ j, ‖(f j : R3 → ℂ) x‖ ^ 2 ≤ ∑ j, Vb x * ‖E j x‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hx j
      _ = Vb x * ∑ j, ‖E j x‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ Vb x * I := mul_le_mul_of_nonneg_left ((hpt x).trans hK) (hV0 x)
  have hint : Integrable (fun x => Vb x * I) := hVi.mul_const I
  have h0 : 0 ≤ᵐ[volume] fun x => Vb x * I := ae_of_all _ fun x => mul_nonneg (hV0 x) hI
  have heq := ofReal_integral_eq_lintegral_ofReal hint h0
  calc (∫⁻ x, ∑ j, ‖(f j : R3 → ℂ) x‖ₑ ^ 2).toReal
      ≤ (∫⁻ x, ENNReal.ofReal (Vb x * I)).toReal :=
        ENNReal.toReal_mono (by rw [← heq]; exact ENNReal.ofReal_ne_top) (lintegral_mono_ae hpt2)
    _ = ∫ x, Vb x * I := by rw [← heq, ENNReal.toReal_ofReal (integral_nonneg fun x =>
          mul_nonneg (hV0 x) hI)]
    _ = I * ∫ x, Vb x := by rw [integral_mul_const, mul_comm]

/-- **(b)** `𝒰* ℒ_τ` is compact (Hilbert–Schmidt, `HSCompact`). -/
theorem isCompactOperator_tailUstar_lowCut (hτ : 0 < τ) (hR : 0 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    {Vb : R3 → ℝ} (hVm : Measurable Vb) {Mb : ℝ} (hVM : ∀ x, Vb x ≤ Mb) (hV0 : ∀ x, 0 ≤ Vb x)
    (hVi : Integrable Vb) :
    IsCompactOperator (adjoint (tailU hτ.ne' F Lχ (sqrtCoef hVm hVM)) ∘L lowCut τ R) :=
  isCompactOperator_of_besselBound
    (besselBound_tailUstar_lowCut hτ hR hΦ hχ hχc hχ1 hL hVm hVM hV0 hVi)

end Low

end MathlibExt.Analysis.Scattering.W12TailHS3D
