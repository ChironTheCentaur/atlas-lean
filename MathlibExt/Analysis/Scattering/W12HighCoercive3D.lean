/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ReferenceOp3D
import Mathlib

/-!
# High-frequency coercivity of `𝒯 = 𝒯₀ + 𝒜 ℛ 𝒜` (RC1 positive tail, PT3b piece b3)

arXiv 2612.17170v3, proof of `lem:moving-inverse`: on high frequencies `2π|ξ| > Rτ` the operator
`𝒯` of `W12PartialInverseOps3D` (with the `W^{1,2}` perturbation form `formR`) is coercive. This is
the `hcoer` hypothesis of `W12ReferenceOp3D.exists_refOp_inverse`.

* `inner_Ld_opA`: the derivative analogue of `W12TailHS3D.inner_Lχ_opA`. For a realisation
  `Ld ψ = η DΦ_m ψ` agreeing with `∂_m u` on Schwartz `u`,
  `⟪θ, Ld 𝒜 z⟫ = ⟪-2πi⟨ξ,m⟩ 𝓕(ηθ) |p_ζ|^{-1/2}, 𝓕 z⟫` (Parseval and `fourier_lineDerivOp_eq`;
  no density argument in a weighted space is needed).
* `norm_Ld_opA_highCut_le`: `‖η ∂_m Φ 𝒜 ℋz‖ ≤ ‖(1 - 1_low) 2π⟨ξ,m⟩ |p_ζ|^{-1/2} ẑ‖` for `|η| ≤ 1`;
  `norm_Lχ_opA_highCut_le`: `‖η Φ 𝒜 ℋz‖ ≤ √2/(Rτ) ‖z‖`.
* `re_neg_inner_opA_phase`: `-Re ⟪𝒜y, σ 𝒜y⟫ = ∫ Re(-σ) |ŷ|²`, and `re_neg_habPhase`:
  `Re(-σ) = (|k|² - 2τ⟨e₂,k⟩)/|p_ζ(k)|`, `k = 2πξ`.
* `re_formR_ge`: `Re ℛ(v,v) ≥ Σ_m [(λ-1)‖a_m‖² - ‖r‖(2|ζ_m|‖a_m‖‖b‖ + |ζ_m|²‖b‖²)
  - 2‖G_m‖‖a_m‖‖b‖] - ‖V‖‖b‖²` from `λ - 1 ≤ Re r` a.e. (no sign condition on `V`, no `ζ·ζ = 0`).
* `coercive_highCut`: **`λ/8 ‖ℋx‖² ≤ Re ⟪ℋx, 𝒯 ℋx⟫`** for `0 < λ ≤ 2`, `λ(R - 4) ≥ 8`,
  `16 K₃ ≤ λ(Rτ)²` with `K₃ = coerK λ ζ r V G = Σ_m ((2‖r‖|ζ_m| + 2‖G_m‖)²/(2λ) + ‖r‖|ζ_m|²) + ‖V‖`
  (the paper's `R ≥ R₀(λ)(1 + ‖G‖∞/τ)`, with `τ`-sized `|ζ|` absorbed in `‖r‖|ζ|² ≲ ‖r‖τ²`).
* `exists_refOp_inverse_formR`: hence `𝒮 = ℒ𝒯₀ℒ + ℋ𝒯ℋ` is invertible, `‖𝒮⁻¹‖ ≤ max 1 (8/λ)`.

The realisation hypotheses are exactly the first two clauses of `HabRealise6` plus the cut-off maps
`Lφ = ηΦ`, `Ld m = η DΦ_{e_m}` used by `formR` (`hLφ`/`hLd` as in `W12PhysicalWeakEq3D`).

## Status

DONE (piece b3). Open in PT3b: the Bessel bounds of the three pieces of `T_g - 𝒮` (piece b4).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12HighCoercive3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: generalities -/

section General

theorem norm_sq_eq_integral (f : L2) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def, ← integral_re]
  · simp only [inner_self_eq_norm_sq]
  · exact (L2.integrable_inner f f)

theorem highCut_highCut (τ R : ℝ) (x : L2) : highCut τ R (highCut τ R x) = highCut τ R x := by
  have h : highCut τ R * highCut τ R = highCut τ R := by
    simp only [highCut, sub_mul, mul_sub, one_mul, mul_one, lowCut_mul_self, sub_self, sub_zero]
  exact congrArg (fun T : L2 →L[ℂ] L2 => T x) h

end General


/-! ## Section 2: the derivative realisation, read on the Fourier side -/

section Deriv

variable {τ R : ℝ} {F : HabFrame}

/-- The Schwartz function `ξ ↦ -2πi⟨ξ, m⟩ 𝓕 w(ξ)`, so that `conj` of it is the symbol of `∂_m`. -/
def derivSym (m : R3) (w : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  (-(2 * π * Complex.I)) • smulLeftCLM ℂ (inner ℝ · m) (𝓕 w)

theorem derivSym_apply (m : R3) (w : 𝓢(R3, ℂ)) (ξ : R3) :
    derivSym m w ξ = -(2 * π * Complex.I) * ((inner ℝ ξ m : ℝ) : ℂ) * (𝓕 w : 𝓢(R3, ℂ)) ξ := by
  have : (inner ℝ · m : R3 → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  simp [derivSym, smulLeftCLM_apply_apply this, mul_assoc]

theorem fourier_lineDeriv_apply (m : R3) (u : 𝓢(R3, ℂ)) (ξ : R3) :
    (𝓕 (∂_{m} u) : 𝓢(R3, ℂ)) ξ =
      2 * π * Complex.I * ((inner ℝ ξ m : ℝ) : ℂ) * (𝓕 u : 𝓢(R3, ℂ)) ξ := by
  have : (inner ℝ · m : R3 → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq]
  simp [smulLeftCLM_apply_apply this, mul_assoc]

/-- The dual element `derivSym m (ηθ) · |p_ζ(2πξ)|^{-1/2} ∈ L²(dξ)`. -/
def dualD (hτ : 0 < τ) (F : HabFrame) {η : R3 → ℝ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η) (m : R3)
    (θ : 𝓢(R3, ℂ)) : L2 :=
  (memLp_mul_wInvSqrt_schwartz F hτ (derivSym m (cutSchwartz hη hηc θ))).toLp _

theorem coeFn_dualD (hτ : 0 < τ) (F : HabFrame) {η : R3 → ℝ}
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η) (m : R3)
    (θ : 𝓢(R3, ℂ)) :
    (dualD hτ F hη hηc m θ : R3 → ℂ) =ᵐ[volume]
      fun ξ => derivSym m (cutSchwartz hη hηc θ) ξ * wInvSqrt (habWDot τ F) ξ :=
  (memLp_mul_wInvSqrt_schwartz F hτ _).coeFn_toLp

/-- **The derivative key identity.** For a realisation `L ψ = η DΦ_m ψ` that agrees with
`∂_m u` on Schwartz functions, `⟪θ, L 𝒜 z⟫ = ⟪derivSym m (ηθ) |p_ζ|^{-1/2}, 𝓕 z⟫`. -/
theorem inner_Ld_opA (hτ : 0 < τ) {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (m : R3) {Ld : HabXDotSp τ F →L[ℂ] L2}
    (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ m ψ x) (θ : 𝓢(R3, ℂ)) (z : L2) :
    ⟪θ.toLp 2, Ld (opA hτ.ne' F z)⟫_ℂ = ⟪dualD hτ F hη hηc m θ, 𝓕 z⟫_ℂ := by
  set e := opA hτ.ne' F
  set G := dualD hτ F hη hηc m θ
  set w := cutSchwartz hη hηc θ
  have hd : DenseRange (fun u : 𝓢(R3, ℂ) => e.symm (habEmbedDot τ F u)) :=
    e.symm.surjective.denseRange.comp (denseRange_habEmbedDot τ F) e.symm.continuous
  have h1 : Continuous fun z : L2 => ⟪θ.toLp 2, Ld (e z)⟫_ℂ :=
    continuous_const.inner (Ld.continuous.comp e.continuous)
  have h2 : Continuous fun z : L2 => ⟪G, (𝓕 z : L2)⟫_ℂ :=
    continuous_const.inner (Lp.fourierTransformₗᵢ R3 ℂ).continuous
  refine congrFun (hd.equalizer h1 h2 (funext fun u => ?_)) z
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hl : ⟪θ.toLp 2, Ld (habEmbedDot τ F u)⟫_ℂ =
      ∫ x, conj (θ x) * ((η x : ℂ) * (∂_{m} u : 𝓢(R3, ℂ)) x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [θ.coeFn_toLp 2 volume, hL (habEmbedDot τ F u), hDΦ m u] with x a b c
    rw [a, b, c, RCLike.inner_apply']
  set z0 := e.symm (habEmbedDot τ F u)
  have hz : ∀ᵐ ξ ∂volume,
      (𝓕 z0 : L2) ξ * wInvSqrt (habWDot τ F) ξ = (𝓕 u : 𝓢(R3, ℂ)) ξ := by
    have k1 := coeFn_opA hτ.ne' F z0
    rw [show opA hτ.ne' F z0 = habEmbedDot τ F u from e.apply_symm_apply _] at k1
    have k2 : (habEmbedDot τ F u : R3 → ℂ) =ᵐ[habMuDot τ F] ⇑(𝓕 u : 𝓢(R3, ℂ)) :=
      SchwartzMap.coeFn_toLp _ 2 _
    exact (volume_ac_habMuDot hτ.ne' F).ae_le (k1.symm.trans k2)
  have hr : ⟪G, (𝓕 z0 : L2)⟫_ℂ =
      ∫ ξ, conj ((𝓕 w : 𝓢(R3, ℂ)) ξ) * (𝓕 (∂_{m} u) : 𝓢(R3, ℂ)) ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualD hτ F hη hηc m θ, hz] with ξ a b
    rw [a, fourier_lineDeriv_apply, ← b, RCLike.inner_apply', map_mul, conj_wInvSqrt,
      derivSym_apply]
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hl, hr]
  have hp := SchwartzMap.integral_inner_fourier_fourier w (∂_{m} u)
  simp only [RCLike.inner_apply'] at hp
  rw [hp]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [w, cutSchwartz_apply, map_mul, Complex.conj_ofReal]
  ring

end Deriv

/-! ## Section 3: high-frequency bounds for the realisations -/

section HighBounds

variable {τ R : ℝ} {F : HabFrame}

/-- Off the low ball, `|2πξ|²/2 ≤ |p_ζ(2πξ)|` (`R ≥ 4`). -/
theorem norm_freq_sq_le_habWDot (hτ : 0 < τ) (hR : 4 ≤ R) {ξ : R3} (hξ : ξ ∉ lowSet τ R) :
    ‖freq ξ‖ ^ 2 / 2 ≤ habWDot τ F ξ := by
  simp only [W12TailHS3D.lowSet, Set.mem_ofPred_eq, not_le] at hξ
  have hk : 4 * τ ≤ ‖freq ξ‖ := by rw [norm_freq]; nlinarith
  exact half_norm_sq_le_norm_habSym hτ.le F hk

theorem habWDot_pos_of_not_mem (hτ : 0 < τ) (hR : 4 ≤ R) {ξ : R3} (hξ : ξ ∉ lowSet τ R) :
    0 < habWDot τ F ξ :=
  lt_of_lt_of_le (by positivity) (habWDot_ge_of_not_mem F hτ hR hξ)

theorem norm_wInvSqrt_eq {W : R3 → ℝ} {ξ : R3} (h : 0 < W ξ) :
    ‖wInvSqrt W ξ‖ = (√(W ξ))⁻¹ := by
  rw [wInvSqrt, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h.le _),
    Real.rpow_neg h.le, ← Real.sqrt_eq_rpow]

theorem lowIndFn_conj (ξ : R3) : conj (lowIndFn τ R ξ) = lowIndFn τ R ξ := by
  rcases lowIndFn_mem τ R ξ with h | h <;> rw [h] <;> simp

/-- The high-frequency gradient multiplier `(1 - 1_low) 2πi⟨ξ,m⟩ |p_ζ|^{-1/2} 𝓕 z`. -/
def qFn (τ R : ℝ) (F : HabFrame) (m : R3) (z : L2) : R3 → ℂ := fun ξ =>
  (1 - lowIndFn τ R ξ) * (2 * π * Complex.I * ((inner ℝ ξ m : ℝ) : ℂ)) *
    wInvSqrt (habWDot τ F) ξ * (𝓕 z : L2) ξ

theorem norm_qFn_le (hτ : 0 < τ) (hR : 4 ≤ R) (m : R3) (z : L2) (ξ : R3) :
    ‖qFn τ R F m z ξ‖ ≤ √2 * ‖m‖ * ‖(𝓕 z : L2) ξ‖ := by
  unfold qFn
  by_cases hl : ξ ∈ lowSet τ R
  · simp only [lowIndFn, Set.indicator_of_mem hl, Pi.one_apply, sub_self, zero_mul, norm_zero]
    positivity
  · simp only [lowIndFn, Set.indicator_of_notMem hl, sub_zero, one_mul]
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hW := habWDot_pos_of_not_mem (F := F) hτ hR hl
    have hk := norm_freq_sq_le_habWDot (F := F) hτ hR hl
    rw [norm_wInvSqrt_eq hW]
    have h2 : ‖2 * π * Complex.I * ((inner ℝ ξ m : ℝ) : ℂ)‖ = 2 * π * |inner ℝ ξ m| := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
    rw [h2]
    have hs : 0 < √(habWDot τ F ξ) := Real.sqrt_pos.mpr hW
    rw [← div_eq_mul_inv, div_le_iff₀ hs]
    have hin : |inner ℝ ξ m| ≤ ‖ξ‖ * ‖m‖ := abs_real_inner_le_norm ξ m
    rw [norm_freq] at hk
    have hsq : (2 * π * ‖ξ‖) ^ 2 ≤ (√2 * √(habWDot τ F ξ)) ^ 2 := by
      rw [mul_pow (√2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt hW.le]; linarith
    have hle : 2 * π * ‖ξ‖ ≤ √2 * √(habWDot τ F ξ) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
    calc 2 * π * |inner ℝ ξ m| ≤ 2 * π * (‖ξ‖ * ‖m‖) := by gcongr
      _ = (2 * π * ‖ξ‖) * ‖m‖ := by ring
      _ ≤ (√2 * √(habWDot τ F ξ)) * ‖m‖ := by gcongr
      _ = √2 * ‖m‖ * √(habWDot τ F ξ) := by ring

theorem memLp_qFn (hτ : 0 < τ) (hR : 4 ≤ R) (m : R3) (z : L2) :
    MemLp (qFn τ R F m z) 2 volume := by
  have hWm := (continuous_habWDot τ F).measurable
  have hlm : Measurable (lowIndFn τ R) :=
    measurable_one.indicator (measurableSet_lowSet τ R)
  have hm : AEStronglyMeasurable (qFn τ R F m z) volume := by
    unfold qFn
    refine (((measurable_const.sub hlm).mul ?_).mul
      (measurable_wInvSqrt hWm)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    exact measurable_const.mul (Complex.measurable_ofReal.comp
      ((continuous_id.inner continuous_const).measurable))
  refine MemLp.of_le ((Lp.memLp (𝓕 z : L2)).const_mul (√2 * ‖m‖ : ℂ)) hm
    (Filter.Eventually.of_forall fun ξ => ?_)
  refine (norm_qFn_le hτ hR m z ξ).trans (le_of_eq ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `qFn` as an element of `L²`. -/
def qL (hτ : 0 < τ) (hR : 4 ≤ R) (F : HabFrame) (m : R3) (z : L2) : L2 :=
  (memLp_qFn (F := F) hτ hR m z).toLp _

/-- **The high-frequency gradient bound** `‖η ∂_m Φ 𝒜 ℋz‖ ≤ ‖(1 - 1_low) 2π⟨ξ,m⟩ |p_ζ|^{-1/2} ẑ‖`
for a real smooth compactly supported cut-off `|η| ≤ 1`. -/
theorem norm_Ld_opA_highCut_le (hτ : 0 < τ) (hR : 4 ≤ R) {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1) (m : R3) {Ld : HabXDotSp τ F →L[ℂ] L2}
    (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ m ψ x) (z : L2) :
    ‖Ld (opA hτ.ne' F (highCut τ R z))‖ ≤ ‖qL hτ hR F m z‖ := by
  refine norm_le_of_inner_schwartz (norm_nonneg _) fun θ => ?_
  rw [inner_Ld_opA hτ hDΦ hη hηc m hL θ]
  set G := dualD hτ F hη hηc m θ
  set mc := mulCoef (lowInd τ R)
  have hFH : (𝓕 (highCut τ R z) : L2) = 𝓕 z - mc (𝓕 z) := by
    have hz : highCut τ R z = z - lowCut τ R z := by simp [highCut]
    rw [fourier_eq_lie, fourier_eq_lie, hz, map_sub, lowCut_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hG : ⟪G, (𝓕 (highCut τ R z) : L2)⟫_ℂ = ⟪G - mc G, (𝓕 z : L2)⟫_ℂ := by
    rw [hFH, inner_sub_right, inner_sub_left, inner_mulCoef_lowInd]
  set w := cutSchwartz hη hηc θ
  have hQ : ⟪G - mc G, (𝓕 z : L2)⟫_ℂ =
      ⟪(𝓕 w : 𝓢(R3, ℂ)).toLp 2 (volume : Measure R3), qL hτ hR F m z⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub G (mc G), coeFn_mulCoef (lowInd τ R) G, coeFn_lowInd τ R,
      coeFn_dualD hτ F hη hηc m θ, SchwartzMap.coeFn_toLp (𝓕 w) 2 volume,
      (memLp_qFn (F := F) hτ hR m z).coeFn_toLp] with ξ a b c d e f
    rw [a, Pi.sub_apply, b, c, d, e, qL, f, RCLike.inner_apply', RCLike.inner_apply', qFn,
      derivSym_apply]
    simp only [map_sub, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      conj_wInvSqrt, lowIndFn_conj]
    ring
  rw [hG, hQ]
  refine (norm_inner_le_norm _ _).trans ?_
  have hw : ‖w.toLp 2 (volume : Measure R3)‖ ≤ ‖θ.toLp 2 (volume : Measure R3)‖ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans (by rw [one_mul])
    filter_upwards [w.coeFn_toLp 2 volume, θ.coeFn_toLp 2 volume] with x a b
    rw [a, b, cutSchwartz_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη1 x)
  have hFw : ‖(𝓕 w : 𝓢(R3, ℂ)).toLp 2 (volume : Measure R3)‖ =
      ‖w.toLp 2 (volume : Measure R3)‖ := by
    rw [← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]
  rw [hFw, mul_comm]
  gcongr

end HighBounds

/-! ## Section 4: the flat part `-Re ⟪𝒜y, σ 𝒜y⟫` on the Fourier side -/

section Flat

variable {τ R : ℝ} {F : HabFrame}

theorem integrable_norm_sq (g : L2) : Integrable (fun ξ => ‖g ξ‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)

theorem ofReal_mul_wInvSqrt_sq {W : R3 → ℝ} {ξ : R3} (h : 0 < W ξ) :
    (W ξ : ℂ) * (wInvSqrt W ξ * wInvSqrt W ξ) = 1 := by
  rw [wInvSqrt, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add h]
  norm_num
  rw [Real.rpow_neg_one, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one]

theorem integral_habMuDot (g : R3 → ℂ) :
    ∫ ξ, g ξ ∂habMuDot τ F = ∫ ξ, (ENNReal.ofReal (habWDot τ F ξ)).toReal • g ξ :=
  integral_withDensity_eq_integral_toReal_smul₀
    (continuous_habWDot τ F).measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g

/-- `⟪𝒜y, σ 𝒜y⟫_{Ẋ^{1/2}_ζ} = ∫ σ |ŷ|²`. -/
theorem inner_opA_phase (hτ : τ ≠ 0) (y : L2) :
    ⟪opA hτ F y, habPhaseDot τ F (opA hτ F y)⟫_ℂ =
      ∫ ξ, habPhase τ F ξ * ((‖(𝓕 y : L2) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [L2.inner_def, integral_habMuDot]
  refine integral_congr_ae ?_
  filter_upwards [(volume_ac_habMuDot hτ F).ae_le (coeFn_opA hτ F y),
    (volume_ac_habMuDot hτ F).ae_le (coeFn_habPhaseDot F (opA hτ F y)),
    habWDot_pos_ae hτ F] with ξ a b c
  rw [b, a, ENNReal.toReal_ofReal c.le, RCLike.inner_apply']
  simp only [Complex.real_smul, map_mul, conj_wInvSqrt]
  have hw := ofReal_mul_wInvSqrt_sq c
  have hcz := Complex.conj_mul' ((𝓕 y : L2) ξ)
  push_cast
  linear_combination (habPhase τ F ξ * (starRingEnd ℂ) ((𝓕 y : L2) ξ) * (𝓕 y : L2) ξ) * hw +
    habPhase τ F ξ * hcz

theorem integrable_phase_mul (g : L2) :
    Integrable (fun ξ => habPhase τ F ξ * ((‖g ξ‖ ^ 2 : ℝ) : ℂ)) volume := by
  refine Integrable.mono ((integrable_norm_sq g).ofReal (𝕜 := ℂ))
    ((measurable_habPhase τ F).aestronglyMeasurable.mul
      (integrable_norm_sq g).ofReal.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_habPhase, one_mul]
  exact le_rfl

/-- **The flat part**: `-Re ⟪𝒜y, σ 𝒜y⟫ = ∫ Re(-σ) |ŷ|²`. -/
theorem re_neg_inner_opA_phase (hτ : τ ≠ 0) (y : L2) :
    re (-⟪opA hτ F y, habPhaseDot τ F (opA hτ F y)⟫_ℂ) =
      ∫ ξ, re (-habPhase τ F ξ) * ‖(𝓕 y : L2) ξ‖ ^ 2 := by
  rw [inner_opA_phase hτ y, ← integral_neg]
  have hi : Integrable (fun ξ => -(habPhase τ F ξ * ((‖(𝓕 y : L2) ξ‖ ^ 2 : ℝ) : ℂ))) volume :=
    (integrable_phase_mul _).neg
  rw [← integral_re hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  change re (-(habPhase τ F ξ * ((‖(𝓕 y : L2) ξ‖ ^ 2 : ℝ) : ℂ))) =
    re (-habPhase τ F ξ) * ‖(𝓕 y : L2) ξ‖ ^ 2
  rw [← neg_mul, RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_mul_ofReal]

/-- `‖Lχ 𝒜 ℋz‖ ≤ √2/(Rτ) ‖z‖` (from the proof of `norm_tailUstar_highCut_le`). -/
theorem norm_Lχ_opA_highCut_le (hτ : 0 < τ) (hR : 4 ≤ R) {Φ : HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    (z : L2) : ‖Lχ (opA hτ.ne' F (highCut τ R z))‖ ≤ √2 / (R * τ) * ‖z‖ := by
  have hRτ : 0 < R * τ := by positivity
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

end Flat

/-! ## Section 5: the perturbation form, from below -/

section Form

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem norm_inner_mulCoef_le (c : Lp ℂ ∞ (volume : Measure R3)) (x y : L2) :
    ‖⟪x, mulCoef c y⟫_ℂ‖ ≤ ‖c‖ * ‖x‖ * ‖y‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  have := ((mulCoef c).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (norm_mulCoef_le c) (norm_nonneg _))
  nlinarith [norm_nonneg x]

/-- **Ellipticity.** If `λ - 1 ≤ Re r` a.e., then `(λ - 1)‖a‖² ≤ Re ⟪a, r a⟫`. -/
theorem re_inner_mulCoef_ge (r : Lp ℂ ∞ (volume : Measure R3)) {lam : ℝ}
    (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x)) (a : L2) :
    (lam - 1) * ‖a‖ ^ 2 ≤ re ⟪a, mulCoef r a⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner a (mulCoef r a)),
    norm_sq_eq_integral, ← integral_const_mul]
  refine integral_mono_ae ((integrable_norm_sq a).const_mul _)
    (L2.integrable_inner a (mulCoef r a)).re ?_
  filter_upwards [hr, coeFn_mulCoef r a] with x h1 h2
  rw [h2, RCLike.inner_apply', ← mul_assoc, mul_comm _ (r x), mul_assoc, Complex.conj_mul']
  rw [← Complex.ofReal_pow, RCLike.re_to_complex, Complex.re_mul_ofReal]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem re_term_ge (r : Lp ℂ ∞ (volume : Measure R3)) {lam : ℝ}
    (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x)) (z : ℂ) (a b : L2) :
    (lam - 1) * ‖a‖ ^ 2 - ‖r‖ * (2 * ‖z‖ * ‖a‖ * ‖b‖ + ‖z‖ ^ 2 * ‖b‖ ^ 2) ≤
      re ⟪a - (starRingEnd ℂ) z • b, mulCoef r (a + z • b)⟫_ℂ := by
  have hT : ⟪a - (starRingEnd ℂ) z • b, mulCoef r (a + z • b)⟫_ℂ =
      ⟪a, mulCoef r a⟫_ℂ + (⟪a, mulCoef r (z • b)⟫_ℂ -
        ⟪(starRingEnd ℂ) z • b, mulCoef r (a + z • b)⟫_ℂ) := by
    rw [inner_sub_left, map_add (mulCoef r) a (z • b), inner_add_right]
    ring
  have e1 := norm_inner_mulCoef_le r a (z • b)
  have e2 := norm_inner_mulCoef_le r ((starRingEnd ℂ) z • b) (a + z • b)
  have e3 : ‖a + z • b‖ ≤ ‖a‖ + ‖z‖ * ‖b‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul])
  rw [norm_smul] at e1 e2
  rw [RCLike.norm_conj] at e2
  have e4 : ‖r‖ * (‖z‖ * ‖b‖) * ‖a + z • b‖ ≤ ‖r‖ * (‖z‖ * ‖b‖) * (‖a‖ + ‖z‖ * ‖b‖) :=
    mul_le_mul_of_nonneg_left e3 (by positivity)
  have e5 := norm_sub_le (⟪a, mulCoef r (z • b)⟫_ℂ)
    (⟪(starRingEnd ℂ) z • b, mulCoef r (a + z • b)⟫_ℂ)
  have e6 := abs_re_le_norm (⟪a, mulCoef r (z • b)⟫_ℂ -
    ⟪(starRingEnd ℂ) z • b, mulCoef r (a + z • b)⟫_ℂ)
  rw [abs_le] at e6
  have hA := re_inner_mulCoef_ge r hr a
  rw [hT, map_add]
  have e7 : ‖r‖ * ‖a‖ * (‖z‖ * ‖b‖) + ‖r‖ * (‖z‖ * ‖b‖) * (‖a‖ + ‖z‖ * ‖b‖) =
      ‖r‖ * (2 * ‖z‖ * ‖a‖ * ‖b‖ + ‖z‖ ^ 2 * ‖b‖ ^ 2) := by ring
  linarith

theorem re_cross_le (c : Lp ℂ ∞ (volume : Measure R3)) (a b : L2) :
    re (⟪b, mulCoef c a⟫_ℂ + ⟪a, mulCoef c b⟫_ℂ) ≤ 2 * ‖c‖ * ‖a‖ * ‖b‖ := by
  have g1 := norm_inner_mulCoef_le c b a
  have g2 := norm_inner_mulCoef_le c a b
  have g3 := re_le_norm (⟪b, mulCoef c a⟫_ℂ + ⟪a, mulCoef c b⟫_ℂ)
  have g4 := norm_add_le (⟪b, mulCoef c a⟫_ℂ) (⟪a, mulCoef c b⟫_ℂ)
  have g5 : ‖c‖ * ‖b‖ * ‖a‖ = ‖c‖ * ‖a‖ * ‖b‖ := by ring
  linarith

theorem re_sq_ge (c : Lp ℂ ∞ (volume : Measure R3)) (b : L2) :
    -(‖c‖ * ‖b‖ ^ 2) ≤ re ⟪b, mulCoef c b⟫_ℂ := by
  have h1 := norm_inner_mulCoef_le c b b
  have h2 := abs_re_le_norm (⟪b, mulCoef c b⟫_ℂ)
  rw [abs_le] at h2
  nlinarith

/-- **The perturbation form from below.** With `a_m = Ld m v`, `b = Lφ v`:
`Re ℛ(v, v) ≥ Σ_m [(λ-1)‖a_m‖² - ‖r‖(2|ζ_m|‖a_m‖‖b‖ + |ζ_m|²‖b‖²) - 2‖G_m‖‖a_m‖‖b‖] - ‖V‖‖b‖²`. -/
theorem re_formR_ge (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (Lφ : X →L[ℂ] L2) (Ld : Fin 3 → X →L[ℂ] L2)
    {lam : ℝ} (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x)) (v : X) :
    ∑ m, ((lam - 1) * ‖Ld m v‖ ^ 2
        - ‖r‖ * (2 * ‖ζ m‖ * ‖Ld m v‖ * ‖Lφ v‖ + ‖ζ m‖ ^ 2 * ‖Lφ v‖ ^ 2)
        - 2 * ‖G m‖ * ‖Ld m v‖ * ‖Lφ v‖) - ‖V‖ * ‖Lφ v‖ ^ 2 ≤
      re (formR ζ r V G Lφ Ld v v) := by
  rw [formR_apply, map_add, map_sub, map_sum, map_sum]
  have hV := re_sq_ge V (Lφ v)
  have hs : ∑ m, ((lam - 1) * ‖Ld m v‖ ^ 2
        - ‖r‖ * (2 * ‖ζ m‖ * ‖Ld m v‖ * ‖Lφ v‖ + ‖ζ m‖ ^ 2 * ‖Lφ v‖ ^ 2)
        - 2 * ‖G m‖ * ‖Ld m v‖ * ‖Lφ v‖) ≤
      ∑ m, (re (coefForm r (Ld m + ζ m • Lφ) (Ld m - (starRingEnd ℂ) (ζ m) • Lφ) v v)
        - re (coefForm (G m) (Ld m) Lφ v v + coefForm (G m) Lφ (Ld m) v v)) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 := re_term_ge r hr (ζ m) (Ld m v) (Lφ v)
    have h2 := re_cross_le (G m) (Ld m v) (Lφ v)
    simp only [coefForm_apply, add_apply, sub_apply, smul_apply] at h1 h2 ⊢
    linarith
  rw [← Finset.sum_sub_distrib, coefForm_apply]
  linarith

end Form

/-! ## Section 6: pointwise symbol facts off the low ball -/

section Symbol

variable {τ R : ℝ} {F : HabFrame}

theorem sum_inner_unitE_sq (ξ : R3) : ∑ m, (inner ℝ ξ (unitE m)) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [unitE, EuclideanSpace.inner_single_right]
  simp [Real.norm_eq_abs, sq_abs]

theorem habWDot_le_of_freq (τ : ℝ) (hτ : 0 ≤ τ) (F : HabFrame) (ξ : R3) :
    habWDot τ F ξ ≤ ‖freq ξ‖ ^ 2 + 4 * τ * ‖freq ξ‖ := by
  unfold habWDot habSym
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, Complex.add_im, Complex.mul_im,
    add_zero, zero_add]
  have h1 := abs_real_inner_le_norm F.e2 (freq ξ)
  have h2 := abs_real_inner_le_norm F.e1 (freq ξ)
  rw [F.norm_e2, one_mul] at h1
  rw [F.norm_e1, one_mul] at h2
  have h3 : |-‖freq ξ‖ ^ 2 + 2 * τ * inner ℝ F.e2 (freq ξ)| ≤
      ‖freq ξ‖ ^ 2 + 2 * τ * ‖freq ξ‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_nonneg hτ,
      abs_two]
    gcongr
  have h4 : |2 * τ * inner ℝ F.e1 (freq ξ)| ≤ 2 * τ * ‖freq ξ‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hτ, abs_two]
    gcongr
  linarith

/-- `Re(-σ) = (|k|² - 2τ⟨e₂,k⟩)/|p_ζ(k)|` where `p_ζ(k) ≠ 0`, `k = 2πξ`. -/
theorem re_neg_habPhase {ξ : R3} (hW : 0 < habWDot τ F ξ) :
    re (-habPhase τ F ξ) =
      (‖freq ξ‖ ^ 2 - 2 * τ * inner ℝ F.e2 (freq ξ)) / habWDot τ F ξ := by
  have hp : habSym τ F (freq ξ) ≠ 0 := by
    intro h; unfold habWDot at hW; rw [h, norm_zero] at hW; exact lt_irrefl _ hW
  unfold habPhase
  simp only [hp, ↓reduceIte]
  rw [RCLike.re_to_complex, Complex.neg_re, Complex.div_ofReal_re]
  unfold habWDot
  simp only [habSym, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero]
  ring

/-- **The pointwise coercivity of the flat symbol.** For `|k| ≥ Rτ`, `0 < W ≤ |k|² + 4τ|k|`,
`⟨e₂,k⟩ ≤ |k|`, `λ(R - 4) ≥ 8`:
`(|k|² - 2τ⟨e₂,k⟩)/W ≥ λ/4 + (1 - λ/2)|k|²/W`. -/
theorem flat_pointwise {K W e τ R lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hRl : 8 ≤ lam * (R - 4))
    (hK : R * τ ≤ K) (hW : 0 < W) (hWle : W ≤ K ^ 2 + 4 * τ * K) (he : e ≤ K) :
    lam / 4 + (1 - lam / 2) * K ^ 2 / W ≤ (K ^ 2 - 2 * τ * e) / W := by
  have hR4 : 4 < R := by nlinarith
  have hK0 : 0 < K := lt_of_lt_of_le (by nlinarith) hK
  have hrw : lam / 4 + (1 - lam / 2) * K ^ 2 / W = (lam / 4 * W + (1 - lam / 2) * K ^ 2) / W := by
    field_simp
  rw [hrw, div_le_div_iff_of_pos_right hW]
  have h1 : lam * R * τ ≤ lam * K := by nlinarith
  have h2 : (8 + 4 * lam) * τ ≤ lam * K := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
  have h4 := mul_le_mul_of_nonneg_left hWle (by positivity : (0:ℝ) ≤ lam / 4)
  have h5 := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2 * τ)
  nlinarith

end Symbol

/-! ## Section 7: high-frequency coercivity of `𝒯` -/

section Coercive

variable {τ R : ℝ} {F : HabFrame}

theorem qFn_of_mem (m : R3) (z : L2) {ξ : R3} (hl : ξ ∈ lowSet τ R) : qFn τ R F m z ξ = 0 := by
  simp [qFn, lowIndFn, Set.indicator_of_mem hl]

theorem sum_norm_qFn_sq (hτ : 0 < τ) (hR : 4 ≤ R) (z : L2) {ξ : R3} (hl : ξ ∉ lowSet τ R) :
    ∑ m, ‖qFn τ R F (unitE m) z ξ‖ ^ 2 =
      ‖freq ξ‖ ^ 2 / habWDot τ F ξ * ‖(𝓕 z : L2) ξ‖ ^ 2 := by
  have hW := habWDot_pos_of_not_mem (F := F) hτ hR hl
  have h1 : ∀ m, ‖qFn τ R F (unitE m) z ξ‖ ^ 2 =
      (2 * π) ^ 2 * (inner ℝ ξ (unitE m)) ^ 2 / habWDot τ F ξ * ‖(𝓕 z : L2) ξ‖ ^ 2 := by
    intro m
    simp only [qFn, lowIndFn, Set.indicator_of_notMem hl, sub_zero, one_mul, norm_mul,
      norm_wInvSqrt_eq hW]
    have h2 : ‖(2 : ℂ)‖ * ‖(π : ℂ)‖ * ‖Complex.I‖ * ‖((inner ℝ ξ (unitE m) : ℝ) : ℂ)‖ =
        2 * π * |inner ℝ ξ (unitE m)| := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
    rw [h2, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hW.le, mul_pow, sq_abs]
    field_simp
  simp only [h1]
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, sum_inner_unitE_sq, norm_freq]
  ring

theorem integrable_re_phase (g : L2) :
    Integrable (fun ξ => re (-habPhase τ F ξ) * ‖g ξ‖ ^ 2) volume := by
  refine ((integrable_phase_mul (τ := τ) (F := F) g).neg.re).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  change re (-(habPhase τ F ξ * ((‖g ξ‖ ^ 2 : ℝ) : ℂ))) = re (-habPhase τ F ξ) * ‖g ξ‖ ^ 2
  rw [← neg_mul, RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_mul_ofReal]

theorem norm_qL_sq (hτ : 0 < τ) (hR : 4 ≤ R) (m : R3) (z : L2) :
    ‖qL hτ hR F m z‖ ^ 2 = ∫ ξ, ‖qFn τ R F m z ξ‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_qFn (F := F) hτ hR m z).coeFn_toLp] with ξ h
  rw [qL, h]

theorem integrable_norm_qFn_sq (hτ : 0 < τ) (hR : 4 ≤ R) (m : R3) (z : L2) :
    Integrable (fun ξ => ‖qFn τ R F m z ξ‖ ^ 2) volume :=
  (integrable_norm_sq (qL hτ hR F m z)).congr
    (by filter_upwards [(memLp_qFn (F := F) hτ hR m z).coeFn_toLp] with ξ h; rw [qL, h])

/-- **The flat part beats the gradient comparison**: for `ℋy = y`,
`λ/4 ‖y‖² + (1 - λ/2) Σ_m ‖q_m‖² ≤ -Re ⟪𝒜y, σ 𝒜y⟫`. -/
theorem flat_ge (hτ : 0 < τ) (hR : 4 ≤ R) {lam : ℝ} (hlam : 0 < lam)
    (hRl : 8 ≤ lam * (R - 4)) (y : L2) (hy : highCut τ R y = y) :
    lam / 4 * ‖y‖ ^ 2 + (1 - lam / 2) * ∑ m, ‖qL hτ hR F (unitE m) y‖ ^ 2 ≤
      ∫ ξ, re (-habPhase τ F ξ) * ‖(𝓕 y : L2) ξ‖ ^ 2 := by
  have hN : ‖y‖ ^ 2 = ∫ ξ, ‖(𝓕 y : L2) ξ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, norm_sq_eq_integral]
  simp only [norm_qL_sq, hN]
  rw [← integral_finsetSum _ fun m _ => integrable_norm_qFn_sq hτ hR (unitE m) y,
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_norm_sq _).const_mul _)
      ((integrable_finsetSum _ fun m _ => integrable_norm_qFn_sq hτ hR (unitE m) y).const_mul _)]
  refine integral_mono_ae (((integrable_norm_sq _).const_mul _).add
      ((integrable_finsetSum _ fun m _ => integrable_norm_qFn_sq hτ hR (unitE m) y).const_mul _))
    (integrable_re_phase _) ?_
  have hv := fourier_highCut τ R y
  rw [hy] at hv
  filter_upwards [hv] with ξ hξ
  by_cases hl : ξ ∈ lowSet τ R
  · have h0 : (𝓕 y : L2) ξ = 0 := by
      have : (𝓕 y : L2) ξ = (1 - lowIndFn τ R ξ) * (𝓕 y : L2) ξ := hξ
      simpa [lowIndFn, Set.indicator_of_mem hl] using this
    simp [h0, qFn_of_mem _ _ hl]
  · rw [sum_norm_qFn_sq hτ hR y hl]
    have hW := habWDot_pos_of_not_mem (F := F) hτ hR hl
    rw [re_neg_habPhase hW]
    have hK : R * τ ≤ ‖freq ξ‖ := by
      simp only [W12TailHS3D.lowSet, Set.mem_ofPred_eq, not_le] at hl
      rw [norm_freq]; linarith
    have he : inner ℝ F.e2 (freq ξ) ≤ ‖freq ξ‖ := by
      have := real_inner_le_norm F.e2 (freq ξ)
      rwa [F.norm_e2, one_mul] at this
    have hp := flat_pointwise hτ hlam hRl hK hW (habWDot_le_of_freq τ hτ.le F ξ) he
    have hn := sq_nonneg ‖(𝓕 y : L2) ξ‖
    have := mul_le_mul_of_nonneg_right hp hn
    calc lam / 4 * ‖(𝓕 y : L2) ξ‖ ^ 2 +
          (1 - lam / 2) * (‖freq ξ‖ ^ 2 / habWDot τ F ξ * ‖(𝓕 y : L2) ξ‖ ^ 2)
        = (lam / 4 + (1 - lam / 2) * ‖freq ξ‖ ^ 2 / habWDot τ F ξ) * ‖(𝓕 y : L2) ξ‖ ^ 2 := by
          ring
      _ ≤ _ := this

theorem per_m_ge {lam Q A B rr z g : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 2) (hA0 : 0 ≤ A)
    (hAQ : A ≤ Q) :
    -(((2 * rr * z + 2 * g) ^ 2 / (2 * lam) + rr * z ^ 2) * B ^ 2) ≤
      (1 - lam / 2) * Q ^ 2 + ((lam - 1) * A ^ 2 - rr * (2 * z * A * B + z ^ 2 * B ^ 2)
        - 2 * g * A * B) := by
  have hq : A ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hA0 hAQ 2
  have h5 : 0 ≤ (lam * A - (2 * rr * z + 2 * g) * B) ^ 2 / (2 * lam) := by positivity
  have h6 : (lam * A - (2 * rr * z + 2 * g) * B) ^ 2 / (2 * lam) =
      lam / 2 * A ^ 2 - (2 * rr * z + 2 * g) * A * B +
        (2 * rr * z + 2 * g) ^ 2 / (2 * lam) * B ^ 2 := by
    field_simp; ring
  have h7 : 0 ≤ (1 - lam / 2) * (Q ^ 2 - A ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The constant of the lower-order terms:
`K₃ = Σ_m ((2‖r‖|ζ_m| + 2‖G_m‖)²/(2λ) + ‖r‖|ζ_m|²) + ‖V‖`. -/
def coerK (lam : ℝ) (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) : ℝ :=
  ∑ m, ((2 * ‖r‖ * ‖ζ m‖ + 2 * ‖G m‖) ^ 2 / (2 * lam) + ‖r‖ * ‖ζ m‖ ^ 2) + ‖V‖

/-- **High-frequency coercivity of `𝒯 = 𝒯₀ + 𝒜 ℛ 𝒜`** (piece b3, the `hcoer` hypothesis of
`W12ReferenceOp3D.exists_refOp_inverse`). For the perturbation form `ℛ = formR ζ r V G Lφ Ld` with
`HabRealise6`-type realisations `Lφ = ηΦ`, `Ld m = η ∂_m Φ` (`η` real, smooth, compactly
supported, `|η| ≤ 1`), ellipticity `λ - 1 ≤ Re r` a.e. (`0 < λ ≤ 2`), and the cut
`λ(R - 4) ≥ 8`, `16 K₃ ≤ λ (Rτ)²`:
`λ/8 ‖ℋx‖² ≤ Re ⟪ℋx, 𝒯 ℋx⟫` for every `x ∈ L²`. -/
theorem coercive_highCut (hτ : 0 < τ) (hR : 4 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 2) (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x))
    (hRl : 8 ≤ lam * (R - 4)) (hK : 16 * coerK lam ζ r V G ≤ lam * (R * τ) ^ 2) (x : L2) :
    lam / 8 * ‖highCut τ R x‖ ^ 2 ≤
      re ⟪highCut τ R x, opT hτ.ne' F (formR ζ r V G Lφ Ld) (highCut τ R x)⟫_ℂ := by
  have hy := highCut_highCut τ R x
  generalize highCut τ R x = y at hy ⊢
  rw [inner_opT, map_add, re_neg_inner_opA_phase]
  have hA : ∀ m, ‖Ld m (opA hτ.ne' F y)‖ ≤ ‖qL hτ hR F (unitE m) y‖ := by
    intro m
    have := norm_Ld_opA_highCut_le hτ hR hDΦ hη hηc hη1 (unitE m) (hLd m) y
    rwa [hy] at this
  have hB : ‖Lφ (opA hτ.ne' F y)‖ ≤ √2 / (R * τ) * ‖y‖ := by
    have := norm_Lχ_opA_highCut_le hτ hR hΦ hη hηc hη1 hLφ y
    rwa [hy] at this
  have hFl := flat_ge hτ hR hlam hRl y hy (F := F)
  have hFo := re_formR_ge ζ r V G Lφ Ld hr (opA hτ.ne' F y)
  have hsum : -((∑ m, ((2 * ‖r‖ * ‖ζ m‖ + 2 * ‖G m‖) ^ 2 / (2 * lam) + ‖r‖ * ‖ζ m‖ ^ 2)) *
        ‖Lφ (opA hτ.ne' F y)‖ ^ 2) ≤
      (1 - lam / 2) * ∑ m, ‖qL hτ hR F (unitE m) y‖ ^ 2 +
        ∑ m, ((lam - 1) * ‖Ld m (opA hτ.ne' F y)‖ ^ 2
          - ‖r‖ * (2 * ‖ζ m‖ * ‖Ld m (opA hτ.ne' F y)‖ * ‖Lφ (opA hτ.ne' F y)‖
            + ‖ζ m‖ ^ 2 * ‖Lφ (opA hτ.ne' F y)‖ ^ 2)
          - 2 * ‖G m‖ * ‖Ld m (opA hτ.ne' F y)‖ * ‖Lφ (opA hτ.ne' F y)‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun m _ =>
      per_m_ge hlam hlam1 (norm_nonneg _) (hA m)
  have hRτ : 0 < R * τ := by positivity
  have hB2 : ‖Lφ (opA hτ.ne' F y)‖ ^ 2 ≤ 2 / (R * τ) ^ 2 * ‖y‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hB 2
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at h
    exact h
  have hK0 : 0 ≤ coerK lam ζ r V G := by unfold coerK; positivity
  have hKB : coerK lam ζ r V G * ‖Lφ (opA hτ.ne' F y)‖ ^ 2 ≤ lam / 8 * ‖y‖ ^ 2 := by
    calc coerK lam ζ r V G * ‖Lφ (opA hτ.ne' F y)‖ ^ 2
        ≤ coerK lam ζ r V G * (2 / (R * τ) ^ 2 * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hB2 hK0
      _ = 2 * coerK lam ζ r V G / (R * τ) ^ 2 * ‖y‖ ^ 2 := by ring
      _ ≤ lam / 8 * ‖y‖ ^ 2 := by
          have h8 : 2 * coerK lam ζ r V G / (R * τ) ^ 2 ≤ lam / 8 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
  unfold coerK at hKB
  nlinarith [sq_nonneg ‖y‖]

/-- **`lem:moving-inverse` for the `W^{1,2}` operator**: under the hypotheses of
`coercive_highCut`, the reference operator `𝒮 = ℒ𝒯₀ℒ + ℋ𝒯ℋ` is invertible with
`‖𝒮⁻¹‖ ≤ max 1 (8/λ)` and `‖𝒮‖ ≤ 1 + ‖𝒯‖`. -/
theorem exists_refOp_inverse_formR (hτ : 0 < τ) (hR : 4 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    (hη1 : ∀ x, |η x| ≤ 1)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 2) (hr : ∀ᵐ x ∂volume, lam - 1 ≤ re (r x))
    (hRl : 8 ≤ lam * (R - 4)) (hK : 16 * coerK lam ζ r V G ≤ lam * (R * τ) ^ 2) :
    ∃ Si : L2 →L[ℂ] L2,
      refOp hτ.ne' F R (opT hτ.ne' F (formR ζ r V G Lφ Ld)) * Si = 1 ∧
      Si * refOp hτ.ne' F R (opT hτ.ne' F (formR ζ r V G Lφ Ld)) = 1 ∧
      ‖Si‖ ≤ max 1 (lam / 8)⁻¹ ∧
      ‖refOp hτ.ne' F R (opT hτ.ne' F (formR ζ r V G Lφ Ld))‖ ≤
        1 + ‖opT hτ.ne' F (formR ζ r V G Lφ Ld)‖ :=
  exists_refOp_inverse hτ.ne' F R _ (by positivity)
    (coercive_highCut hτ hR hΦ hDΦ hη hηc hη1 hLφ hLd ζ r V G hlam hlam1 hr hRl hK)

end Coercive

end MathlibExt.Analysis.Scattering.W12HighCoercive3D
