/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ReferenceOp3D
public import MathlibExt.Analysis.Scattering.HabermanCGORealise3D
public import MathlibExt.Analysis.InnerProductSpace.HSCalculus
import Mathlib

/-!
# Hilbert–Schmidt bounds of the three pieces of `T_g - 𝒮` (RC1 positive tail, PT3b-4)

arXiv 2612.17170v3, proof of `lem:moving-inverse`. With `𝒮 = ℒ 𝒯₀ ℒ + ℋ T_g ℋ` (`refOp`) and
`T_g = 𝒯₀ + 𝒜 ℛ 𝒜` (`opT`), `T_g - 𝒮 = ℒ T_g ℋ + ℋ T_g ℒ + ℒ (T_g - 𝒯₀) ℒ`. This file proves
the three Bessel (Hilbert–Schmidt) bounds that `W12ReferenceOp3D.exists_refOp_split` takes as
hypotheses, for the `W^{1,2}` perturbation form `ℛ = formR ζ r V G Lφ Ld` with cut-off
realisations `Lφ = η Φ`, `Ld m = η ∂_m Φ`.

## Route

* `ℒ 𝒯₀ ℋ = 0 = ℋ 𝒯₀ ℒ` (`opT0_mul_lowCut`), so every piece is `ℒ · opPert ℛ · X` or
  `X · opPert ℛ · ℒ` (`lowCut_opT_highCut`, `highCut_opT_lowCut`, `opT_sub_opT0L`).
* `opPert` is additive in the form, and `opPert (coefForm c L₁ L₂) = (L₂ 𝒜)† c (L₁ 𝒜)`
  (`opPert_coefForm`); `(mulCoef c)† = mulCoef c̄` (`adjoint_mulCoef`).
* Low realisations: `Lφ 𝒜 ℒ v = η 𝓕⁻¹(k_low 𝓕 v)` (`W12TailHS3D.Lχ_opA_lowCut_ae`) and, new here,
  `Ld_m 𝒜 ℒ v = η 𝓕⁻¹(2πi⟨ξ,m⟩ k_low 𝓕 v)` (`Ld_opA_lowCut_ae`, Parseval and
  `𝓕(∂_m u) = 2πi⟨ξ,m⟩ û`, no integration by parts).
* Pointwise Bessel: for any `P` with `P v = η 𝓕⁻¹(k 𝓕 v)`,
  `BesselBound (c · P) (‖k‖₂² ∫ |c|² η²)` (`besselBound_mulCoef_realise`).
* `HSCalculus` (ideal + linear-space properties) assembles the ten terms of `formR`.

## Main result

`besselBound_refPieces`: under the realisation hypotheses, the three pieces each satisfy
`BesselBound _ (refPiecesM ...)` with the explicit
`refPiecesM = 2304 · Λ² (1 + (Rτ)²) (1 + ζ̄)² · τ ballE R/(8π³) · J`, where `Λ` bounds
`‖Lφ‖ + Σ‖Ld m‖`, `ζ̄` bounds `|ζ_m|`, and `J = ∫(|r|² + Σ|G_m|² + |V|²) η²` is the local `L²`
mass of the coefficients on the cut-off. This is the quantity that PT4 must show is `o(T^{n-2})`
along the mollified family.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RefPiecesHS3D

open MeasureTheory Real FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12ReferenceOp3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus
open MathlibExt.Analysis.InnerProductSpace.ReferenceOperator
open MathlibExt.Analysis.InnerProductSpace.PositiveTailInverse

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: `L^∞` coefficients -/

section Coef

theorem norm_coef_le (c : Lp ℂ ∞ (volume : Measure R3)) : ∀ᵐ x ∂volume, ‖c x‖ ≤ ‖c‖ := by
  have hfin : eLpNorm c ∞ volume ≠ ⊤ := Lp.eLpNorm_ne_top c
  filter_upwards [ae_le_eLpNormEssSup (f := (c : R3 → ℂ)) (μ := volume)] with x hx
  rw [← eLpNorm_exponent_top] at hx
  rw [Lp.norm_def, ← toReal_enorm]
  exact ENNReal.toReal_mono hfin hx
  exact Lp.aestronglyMeasurable c

theorem memLp_conjFn (c : Lp ℂ ∞ (volume : Measure R3)) :
    MemLp (fun x => conj (c x)) ∞ volume :=
  (Lp.memLp c).of_le (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable c))
    (ae_of_all _ fun x => by rw [RCLike.norm_conj])

/-- The conjugate coefficient `c̄`. -/
def conjCoef (c : Lp ℂ ∞ (volume : Measure R3)) : Lp ℂ ∞ (volume : Measure R3) :=
  (memLp_conjFn c).toLp _

theorem coeFn_conjCoef (c : Lp ℂ ∞ (volume : Measure R3)) :
    (conjCoef c : R3 → ℂ) =ᵐ[volume] fun x => conj (c x) :=
  (memLp_conjFn c).coeFn_toLp

/-- `(mulCoef c)† = mulCoef c̄`. -/
theorem adjoint_mulCoef (c : Lp ℂ ∞ (volume : Measure R3)) :
    adjoint (mulCoef c) = mulCoef (conjCoef c) := by
  symm
  rw [eq_adjoint_iff]
  intro f g
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulCoef (conjCoef c) f, coeFn_mulCoef c g, coeFn_conjCoef c] with x a b d
  rw [a, b, d, RCLike.inner_apply', RCLike.inner_apply', map_mul, RCLike.conj_conj]
  ring

/-- The local `L²` mass `∫ |c|² η²` of a coefficient on the cut-off. -/
def coefJ (c : Lp ℂ ∞ (volume : Measure R3)) (η : R3 → ℝ) : ℝ := ∫ x, ‖c x‖ ^ 2 * η x ^ 2

theorem coefJ_conjCoef (c : Lp ℂ ∞ (volume : Measure R3)) (η : R3 → ℝ) :
    coefJ (conjCoef c) η = coefJ c η := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjCoef c] with x hx
  rw [hx, RCLike.norm_conj]

theorem coefJ_nonneg (c : Lp ℂ ∞ (volume : Measure R3)) (η : R3 → ℝ) : 0 ≤ coefJ c η :=
  integral_nonneg fun x => by positivity

theorem integrable_coefJ (c : Lp ℂ ∞ (volume : Measure R3)) {η : R3 → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) : Integrable (fun x => ‖c x‖ ^ 2 * η x ^ 2) := by
  have h2 : Integrable (fun x => η x ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (f := fun x => η x ^ 2) (by fun_prop)
      (hηc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  refine (h2.const_mul (‖c‖ ^ 2)).mono'
    (((Lp.aestronglyMeasurable c).norm.pow 2).mul (hη.pow 2).aestronglyMeasurable) ?_
  filter_upwards [norm_coef_le c] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity)

end Coef

/-! ## Section 2: `opPert` is additive, and the operator of a coefficient form -/

section Pert

variable {τ : ℝ}

/-- `𝒜` as a bounded operator `L² → Ẋ^{1/2}_ζ`. -/
abbrev opAL (hτ : τ ≠ 0) (F : HabFrame) : L2 →L[ℂ] HabXDotSp τ F :=
  (opA hτ F).toLinearIsometry.toContinuousLinearMap

theorem norm_comp_opAL_le (hτ : τ ≠ 0) (F : HabFrame) (L : HabXDotSp τ F →L[ℂ] L2) :
    ‖L ∘L opAL hτ F‖ ≤ ‖L‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun z => by
    rw [comp_apply]
    exact (L.le_opNorm _).trans (le_of_eq (by rw [show opAL hτ F z = opA hτ F z from rfl,
      norm_opA]))

theorem opPert_add (hτ : τ ≠ 0) (F : HabFrame)
    (R₁ R₂ : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    opPert hτ F (R₁ + R₂) = opPert hτ F R₁ + opPert hτ F R₂ := by
  ext1 z
  refine ext_inner_left ℂ fun w => ?_
  simp only [add_apply, inner_add_right, inner_opPert]

theorem opPert_sub (hτ : τ ≠ 0) (F : HabFrame)
    (R₁ R₂ : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    opPert hτ F (R₁ - R₂) = opPert hτ F R₁ - opPert hτ F R₂ := by
  ext1 z
  refine ext_inner_left ℂ fun w => ?_
  simp only [sub_apply, inner_sub_right, inner_opPert]

theorem opPert_sum (hτ : τ ≠ 0) (F : HabFrame) {ι : Type*} (s : Finset ι)
    (R : ι → HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    opPert hτ F (∑ i ∈ s, R i) = ∑ i ∈ s, opPert hτ F (R i) := by
  ext1 z
  refine ext_inner_left ℂ fun w => ?_
  simp only [sum_apply, inner_sum, inner_opPert]

/-- **`opPert (coefForm c L₁ L₂) = (L₂ 𝒜)† c (L₁ 𝒜)`.** -/
theorem opPert_coefForm (hτ : τ ≠ 0) (F : HabFrame) (c : Lp ℂ ∞ (volume : Measure R3))
    (L₁ L₂ : HabXDotSp τ F →L[ℂ] L2) :
    opPert hτ F (coefForm c L₁ L₂) =
      adjoint (L₂ ∘L opAL hτ F) ∘L mulCoef c ∘L (L₁ ∘L opAL hτ F) := by
  ext1 z
  refine ext_inner_left ℂ fun w => ?_
  change _ = ⟪w, adjoint (L₂ ∘L opAL hτ F) (mulCoef c (L₁ (opAL hτ F z)))⟫_ℂ
  rw [adjoint_inner_right, inner_opPert, coefForm_apply]
  rfl

end Pert

/-! ## Section 3: the derivative realisation on low frequencies -/

section Deriv

variable {τ R : ℝ} {F : HabFrame}

/-- The dual element `-𝓕(∂_m(χθ)) |p_ζ(2πξ)|^{-1/2} ∈ L²(dξ)`. -/
def dualElemD (hτ : 0 < τ) (F : HabFrame) (m : R3) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (θ : 𝓢(R3, ℂ)) : L2 :=
  -(memLp_mul_wInvSqrt_schwartz F hτ (𝓕 (∂_{m} (cutSchwartz hχ hχc θ)))).toLp _

theorem coeFn_dualElemD (hτ : 0 < τ) (F : HabFrame) (m : R3) {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ) (θ : 𝓢(R3, ℂ)) :
    (dualElemD hτ F m hχ hχc θ : R3 → ℂ) =ᵐ[volume] fun ξ =>
      -((𝓕 (∂_{m} (cutSchwartz hχ hχc θ)) : 𝓢(R3, ℂ)) ξ * wInvSqrt (habWDot τ F) ξ) := by
  filter_upwards [Lp.coeFn_neg ((memLp_mul_wInvSqrt_schwartz F hτ
      (𝓕 (∂_{m} (cutSchwartz hχ hχc θ)))).toLp _),
    (memLp_mul_wInvSqrt_schwartz F hτ (𝓕 (∂_{m} (cutSchwartz hχ hχc θ)))).coeFn_toLp] with ξ a b
  rw [dualElemD, a, Pi.neg_apply, b]

/-- **The derivative key identity.** For `Ld ψ = χ DΦ ψ` with `DΦ (ι u) = ∂_m u` on Schwartz `u`,
`⟪θ, Ld 𝒜 z⟫ = ⟪-𝓕(∂_m(χθ)) |p_ζ|^{-1/2}, 𝓕 z⟫`. -/
theorem inner_Ld_opA (hτ : 0 < τ) (m : R3) {DΦ : HabXDotSp τ F → R3 → ℂ}
    (hD : ∀ u, DΦ (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Ld : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (χ x : ℂ) * DΦ ψ x)
    (θ : 𝓢(R3, ℂ)) (z : L2) :
    ⟪θ.toLp 2, Ld (opA hτ.ne' F z)⟫_ℂ = ⟪dualElemD hτ F m hχ hχc θ, 𝓕 z⟫_ℂ := by
  set e := opA hτ.ne' F
  set G := dualElemD hτ F m hχ hχc θ
  set w := cutSchwartz hχ hχc θ
  have hd : DenseRange (fun u : 𝓢(R3, ℂ) => e.symm (habEmbedDot τ F u)) :=
    e.symm.surjective.denseRange.comp (denseRange_habEmbedDot τ F) e.symm.continuous
  have h1 : Continuous fun z : L2 => ⟪θ.toLp 2, Ld (e z)⟫_ℂ :=
    continuous_const.inner (Ld.continuous.comp e.continuous)
  have h2 : Continuous fun z : L2 => ⟪G, (𝓕 z : L2)⟫_ℂ :=
    continuous_const.inner (Lp.fourierTransformₗᵢ R3 ℂ).continuous
  refine congrFun (hd.equalizer h1 h2 (funext fun u => ?_)) z
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hl : ⟪θ.toLp 2, Ld (habEmbedDot τ F u)⟫_ℂ =
      ∫ x, conj (θ x) * ((χ x : ℂ) * (∂_{m} u : 𝓢(R3, ℂ)) x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [θ.coeFn_toLp 2 volume, hL (habEmbedDot τ F u), hD u] with x a b c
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
    filter_upwards [coeFn_dualElemD hτ F m hχ hχc θ, hz] with ξ a b
    rw [a, fourier_lineDeriv_apply u, ← b, fourier_lineDeriv_apply w, RCLike.inner_apply']
    simp only [map_neg, map_mul, conj_wInvSqrt, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [hl, hr]
  have hp := SchwartzMap.integral_inner_fourier_fourier w (∂_{m} u)
  simp only [RCLike.inner_apply'] at hp
  rw [hp]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [w, cutSchwartz_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The low-frequency derivative kernel `2πi⟨ξ,m⟩ 1_{lowSet} |p_ζ(2πξ)|^{-1/2}`. -/
def kD (τ R : ℝ) (F : HabFrame) (m ξ : R3) : ℂ :=
  (2 * π * Complex.I) * (((inner ℝ ξ m : ℝ) : ℂ) * kLow τ R F ξ)

theorem measurable_kD (τ R : ℝ) (F : HabFrame) (m : R3) : Measurable (kD τ R F m) :=
  measurable_const.mul ((Complex.measurable_ofReal.comp
    (continuous_id.inner continuous_const).measurable).mul (measurable_kLow τ R F))

theorem norm_kD_le (hτ : 0 < τ) (hR : 0 ≤ R) (m ξ : R3) :
    ‖kD τ R F m ξ‖ ≤ R * τ * ‖m‖ * ‖kLow τ R F ξ‖ := by
  by_cases hl : ξ ∈ lowSet τ R
  · have h1 : |inner ℝ ξ m| ≤ ‖ξ‖ * ‖m‖ := abs_real_inner_le_norm ξ m
    have h2 : 2 * π * ‖ξ‖ ≤ R * τ := hl
    have h3 : (2 : ℝ) * π * |inner ℝ ξ m| ≤ R * τ * ‖m‖ := by
      nlinarith [pi_pos, norm_nonneg m, norm_nonneg ξ, abs_nonneg (inner ℝ ξ m)]
    have hn : ‖(2 : ℂ) * π‖ * ‖Complex.I‖ = 2 * π := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
      norm_num
    rw [kD, norm_mul, norm_mul, hn, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  · simp [kD, kLow, lowIndFn, Set.indicator_of_notMem hl]

theorem memLp_kD (hτ : 0 < τ) (hR : 0 ≤ R) (m : R3) : MemLp (kD τ R F m) 2 volume :=
  (memLp_kLow hτ hR).of_le_mul (c := R * τ * ‖m‖) (measurable_kD τ R F m).aestronglyMeasurable
    (ae_of_all _ fun ξ => norm_kD_le hτ hR m ξ)

/-- `‖k_D‖²_{L²} ≤ (Rτ‖m‖)² · τ · ballE R/(8π³)`. -/
theorem norm_kD_sq_le (hτ : 0 < τ) (hR : 0 ≤ R) (m : R3) :
    ‖(memLp_kD (F := F) hτ hR m).toLp _‖ ^ 2 ≤ (R * τ * ‖m‖) ^ 2 * (τ * ballE R / (8 * π ^ 3)) := by
  have h : ‖(memLp_kD (F := F) hτ hR m).toLp _‖ ≤
      R * τ * ‖m‖ * ‖(memLp_kLow (F := F) hτ hR).toLp _‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_kD (F := F) hτ hR m).coeFn_toLp,
      (memLp_kLow (F := F) hτ hR).coeFn_toLp] with ξ a b
    rw [a, b]
    exact norm_kD_le hτ hR m ξ
  have hk := norm_kLow_sq_le (F := F) hτ hR
  calc ‖(memLp_kD (F := F) hτ hR m).toLp _‖ ^ 2
      ≤ (R * τ * ‖m‖ * ‖(memLp_kLow (F := F) hτ hR).toLp _‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (R * τ * ‖m‖) ^ 2 * ‖(memLp_kLow (F := F) hτ hR).toLp _‖ ^ 2 := by ring
    _ ≤ (R * τ * ‖m‖) ^ 2 * (τ * ballE R / (8 * π ^ 3)) :=
        mul_le_mul_of_nonneg_left hk (by positivity)

/-- **The low-frequency derivative realisation.** `Ld 𝒜 ℒ_τ v = χ 𝓕⁻¹(k_D 𝓕 v)` a.e. -/
theorem Ld_opA_lowCut_ae (hτ : 0 < τ) (hR : 0 ≤ R) (m : R3) {DΦ : HabXDotSp τ F → R3 → ℂ}
    (hD : ∀ u, DΦ (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    {Ld : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (χ x : ℂ) * DΦ ψ x)
    (v : L2) :
    (Ld (opA hτ.ne' F (lowCut τ R v)) : R3 → ℂ) =ᵐ[volume]
      fun x => (χ x : ℂ) * 𝓕⁻ (fun ξ => kD τ R F m ξ * (𝓕 v : L2) ξ) x := by
  set a := fun ξ => kD τ R F m ξ * (𝓕 v : L2) ξ
  have ha : Integrable a := (memLp_kD hτ hR m).integrable_mul (Lp.memLp (𝓕 v : L2))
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
  have hl : ∫ x, g x • (Ld (opA hτ.ne' F (lowCut τ R v)) : R3 → ℂ) x =
      ⟪θ.toLp 2, Ld (opA hτ.ne' F (lowCut τ R v))⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [θ.coeFn_toLp 2 volume] with x hx
    rw [hx, hθ, RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]
  rw [hl, inner_Ld_opA hτ m hD hχ hχc hL θ]
  rw [L2.inner_def]
  have hr : ∫ ξ, ⟪(dualElemD hτ F m hχ hχc θ : R3 → ℂ) ξ, (𝓕 (lowCut τ R v) : L2) ξ⟫_ℂ =
      ∫ ξ, conj ((𝓕 (cutSchwartz hχ hχc θ) : 𝓢(R3, ℂ)) ξ) * a ξ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualElemD hτ F m hχ hχc θ, fourier_lowCut τ R v] with ξ h1 h2
    rw [h1, fourier_eq_lie, h2, RCLike.inner_apply', fourier_lineDeriv_apply]
    simp only [a, kD, kLow, fourier_eq_lie, map_neg, map_mul, conj_wInvSqrt, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  rw [hr, integral_conj_fourier_mul ha]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change conj (cutSchwartz hχ hχc θ x) * 𝓕⁻ a x = g x • ((χ x : ℂ) * 𝓕⁻ a x)
  rw [cutSchwartz_apply, hθ, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.real_smul]
  ring

end Deriv

/-! ## Section 4: the pointwise Bessel bound for a realised operator -/

section Bessel

set_option maxHeartbeats 1000000 in
/-- **Pointwise Bessel.** If `P v = η 𝓕⁻¹(k 𝓕 v)` a.e. for every `v`, with `k ∈ L²`, then
`BesselBound (c · P) (‖k‖₂² ∫ |c|² η²)`. -/
theorem besselBound_mulCoef_realise (c : Lp ℂ ∞ (volume : Measure R3)) {η : R3 → ℝ}
    (hη : Continuous η) (hηc : HasCompactSupport η) {k : R3 → ℂ} (hk : MemLp k 2 volume)
    {P : L2 →L[ℂ] L2}
    (hP : ∀ v, (P v : R3 → ℂ) =ᵐ[volume] fun x => (η x : ℂ) * 𝓕⁻ (fun ξ => k ξ * (𝓕 v : L2) ξ) x) :
    BesselBound (mulCoef c ∘L P) (‖hk.toLp k‖ ^ 2 * coefJ c η) := by
  intro n v hv
  set K := hk.toLp k
  set E : Fin n → R3 → ℂ := fun j => 𝓕⁻ (fun ξ => k ξ * (𝓕 (v j) : L2) ξ)
  have hFv : Orthonormal ℂ (fun j => (𝓕 (v j) : L2)) :=
    hv.comp_linearIsometryEquiv (Lp.fourierTransformₗᵢ R3 ℂ)
  have hpt : ∀ x, ∑ j, ‖E j x‖ ^ 2 ≤ ‖K‖ ^ 2 := by
    intro x
    have hmx : MemLp (fun ξ => (Real.fourierChar (-⟪ξ, x⟫_ℝ) : ℂ) * conj (k ξ)) 2 volume := by
      refine hk.of_le_mul (c := 1) ?_ (ae_of_all _ fun ξ => ?_)
      · exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).aestronglyMeasurable).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      · rw [norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj, one_mul]
    set Kx := hmx.toLp _
    have hKx : ‖Kx‖ = ‖K‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      refine eLpNorm_congr_norm_ae hmx.aestronglyMeasurable hk.aestronglyMeasurable
        (ae_of_all _ fun ξ => ?_)
      rw [norm_mul, Circle.norm_coe, one_mul, RCLike.norm_conj]
    have hE : ∀ j, E j x = ⟪Kx, (𝓕 (v j) : L2)⟫_ℂ := by
      intro j
      change 𝓕⁻ (fun ξ => k ξ * (𝓕 (v j) : L2) ξ) x = _
      rw [L2.inner_def, fourierInv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hmx.coeFn_toLp] with ξ hξ
      change ((Real.fourierChar ⟪ξ, x⟫_ℝ : Circle) : ℂ) * _ = _
      rw [hξ, RCLike.inner_apply', map_mul, conj_fourierChar_neg, RCLike.conj_conj]
      ring
    have hb := Orthonormal.sum_inner_products_le Kx hFv (s := Finset.univ)
    calc ∑ j, ‖E j x‖ ^ 2 = ∑ j, ‖⟪Kx, (𝓕 (v j) : L2)⟫_ℂ‖ ^ 2 := by simp only [hE]
      _ = ∑ j, ‖⟪(𝓕 (v j) : L2), Kx⟫_ℂ‖ ^ 2 := by simp only [norm_inner_symm]
      _ ≤ ‖Kx‖ ^ 2 := hb
      _ = ‖K‖ ^ 2 := by rw [hKx]
  have hj : ∀ j, ∀ᵐ x ∂volume, ‖(mulCoef c (P (v j)) : R3 → ℂ) x‖ ^ 2
      = ‖c x‖ ^ 2 * η x ^ 2 * ‖E j x‖ ^ 2 := by
    intro j
    filter_upwards [coeFn_mulCoef c (P (v j)), hP (v j)] with x a b
    rw [a, b, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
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
  set f : Fin n → L2 := fun j => mulCoef c (P (v j))
  change ∑ j, ‖f j‖ ^ 2 ≤ _
  rw [Finset.sum_congr rfl (fun j _ => hsq (f j))]
  rw [← ENNReal.toReal_sum (fun j _ => hfin (f j)), ← lintegral_finsetSum' _
    (fun j _ => ((Lp.aestronglyMeasurable (f j)).eNorm).pow_const 2)]
  have hall : ∀ᵐ x ∂volume, ∀ j, ‖(f j : R3 → ℂ) x‖ ^ 2 = ‖c x‖ ^ 2 * η x ^ 2 * ‖E j x‖ ^ 2 :=
    ae_all_iff.mpr hj
  set I := ‖K‖ ^ 2
  have hpt2 : ∀ᵐ x ∂volume, ∑ j, ‖(f j : R3 → ℂ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖c x‖ ^ 2 * η x ^ 2 * I) := by
    filter_upwards [hall] with x hx
    have he : ∑ j, ‖(f j : R3 → ℂ) x‖ₑ ^ 2 = ENNReal.ofReal (∑ j, ‖(f j : R3 → ℂ) x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [he]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ j, ‖(f j : R3 → ℂ) x‖ ^ 2 = ∑ j, ‖c x‖ ^ 2 * η x ^ 2 * ‖E j x‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ => hx j
      _ = ‖c x‖ ^ 2 * η x ^ 2 * ∑ j, ‖E j x‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ‖c x‖ ^ 2 * η x ^ 2 * I := mul_le_mul_of_nonneg_left (hpt x) (by positivity)
  have hint : Integrable (fun x => ‖c x‖ ^ 2 * η x ^ 2 * I) :=
    (integrable_coefJ c hη hηc).mul_const I
  have h0 : 0 ≤ᵐ[volume] fun x => ‖c x‖ ^ 2 * η x ^ 2 * I :=
    ae_of_all _ fun x => by positivity
  have heq := ofReal_integral_eq_lintegral_ofReal hint h0
  calc (∫⁻ x, ∑ j, ‖(f j : R3 → ℂ) x‖ₑ ^ 2).toReal
      ≤ (∫⁻ x, ENNReal.ofReal (‖c x‖ ^ 2 * η x ^ 2 * I)).toReal :=
        ENNReal.toReal_mono (by rw [← heq]; exact ENNReal.ofReal_ne_top) (lintegral_mono_ae hpt2)
    _ = ∫ x, ‖c x‖ ^ 2 * η x ^ 2 * I := by
        rw [← heq, ENNReal.toReal_ofReal (integral_nonneg fun x => by positivity)]
    _ = I * coefJ c η := by rw [integral_mul_const, mul_comm, coefJ]

end Bessel

/-! ## Section 5: two-sided low-frequency Bessel bounds and the form `formR` -/

section LowHS

variable {τ R : ℝ} {F : HabFrame}

/-- `Q ℒ` and `ℒ Q` both have Hilbert–Schmidt bound `M`. -/
def LowHS (τ R : ℝ) (Q : L2 →L[ℂ] L2) (M : ℝ) : Prop :=
  BesselBound (Q ∘L lowCut τ R) M ∧ BesselBound (lowCut τ R ∘L Q) M

theorem LowHS.mono {Q : L2 →L[ℂ] L2} {M M' : ℝ} (h : LowHS τ R Q M) (hM : M ≤ M') :
    LowHS τ R Q M' :=
  ⟨besselBound_mono h.1 hM, besselBound_mono h.2 hM⟩

theorem LowHS.add {Q₁ Q₂ : L2 →L[ℂ] L2} {M₁ M₂ : ℝ} (h₁ : LowHS τ R Q₁ M₁)
    (h₂ : LowHS τ R Q₂ M₂) : LowHS τ R (Q₁ + Q₂) (2 * M₁ + 2 * M₂) := by
  refine ⟨?_, ?_⟩
  · rw [add_comp]; exact besselBound_add h₁.1 h₂.1
  · rw [comp_add]; exact besselBound_add h₁.2 h₂.2

theorem LowHS.sub {Q₁ Q₂ : L2 →L[ℂ] L2} {M₁ M₂ : ℝ} (h₁ : LowHS τ R Q₁ M₁)
    (h₂ : LowHS τ R Q₂ M₂) : LowHS τ R (Q₁ - Q₂) (2 * M₁ + 2 * M₂) := by
  refine ⟨?_, ?_⟩
  · rw [sub_comp]; exact besselBound_sub h₁.1 h₂.1
  · rw [comp_sub]; exact besselBound_sub h₁.2 h₂.2

theorem LowHS.sum {ι : Type*} (s : Finset ι) {Q : ι → L2 →L[ℂ] L2} {M : ι → ℝ}
    (h : ∀ i ∈ s, LowHS τ R (Q i) (M i)) :
    LowHS τ R (∑ i ∈ s, Q i) (s.card * ∑ i ∈ s, M i) := by
  refine ⟨?_, ?_⟩
  · have e : (∑ i ∈ s, Q i) ∘L lowCut τ R = ∑ i ∈ s, (Q i ∘L lowCut τ R) := by
      ext1 v; simp only [comp_apply, sum_apply]
    rw [e]; exact besselBound_sum s fun i hi => (h i hi).1
  · have e : lowCut τ R ∘L (∑ i ∈ s, Q i) = ∑ i ∈ s, (lowCut τ R ∘L Q i) := by
      ext1 v; simp only [comp_apply, sum_apply, map_sum]
    rw [e]; exact besselBound_sum s fun i hi => (h i hi).2

set_option maxHeartbeats 1000000 in
/-- **One coefficient form.** If `c L₁ 𝒜 ℒ` and `c̄ L₂ 𝒜 ℒ` have Bessel bounds `M₁`, `M₂`, then
`opPert (coefForm c L₁ L₂) = (L₂𝒜)† c (L₁𝒜)` is two-sided low Hilbert–Schmidt with
`‖L₂‖² M₁ + ‖L₁‖² M₂`. -/
theorem lowHS_coefForm (hτ : τ ≠ 0) (c : Lp ℂ ∞ (volume : Measure R3))
    {L₁ L₂ : HabXDotSp τ F →L[ℂ] L2} {M₁ M₂ : ℝ}
    (h₁ : BesselBound (mulCoef c ∘L (L₁ ∘L opAL hτ F ∘L lowCut τ R)) M₁)
    (h₂ : BesselBound (mulCoef (conjCoef c) ∘L (L₂ ∘L opAL hτ F ∘L lowCut τ R)) M₂) :
    LowHS τ R (opPert hτ F (coefForm c L₁ L₂)) (‖L₂‖ ^ 2 * M₁ + ‖L₁‖ ^ 2 * M₂) := by
  have hM₁ := besselBound_nonneg h₁
  have hM₂ := besselBound_nonneg h₂
  have n₁ := norm_comp_opAL_le hτ F L₁
  have n₂ := norm_comp_opAL_le hτ F L₂
  refine ⟨?_, ?_⟩
  · have e : opPert hτ F (coefForm c L₁ L₂) ∘L lowCut τ R =
        adjoint (L₂ ∘L opAL hτ F) ∘L (mulCoef c ∘L (L₁ ∘L opAL hτ F ∘L lowCut τ R)) := by
      rw [opPert_coefForm]; rfl
    rw [e]
    refine besselBound_mono (besselBound_comp_left h₁ _) ?_
    rw [adjoint.norm_map]
    have : ‖L₂ ∘L opAL hτ F‖ ^ 2 ≤ ‖L₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n₂ 2
    nlinarith [sq_nonneg ‖L₁‖]
  · rw [← adjoint_mulCoef] at h₂
    have e : lowCut τ R ∘L opPert hτ F (coefForm c L₁ L₂) =
        adjoint (adjoint (mulCoef c) ∘L (L₂ ∘L opAL hτ F ∘L lowCut τ R)) ∘L
          (L₁ ∘L opAL hτ F) := by
      ext1 z
      refine ext_inner_left ℂ fun w => ?_
      change ⟪w, lowCut τ R (opPert hτ F (coefForm c L₁ L₂) z)⟫_ℂ =
        ⟪w, adjoint (adjoint (mulCoef c) ∘L (L₂ ∘L opAL hτ F ∘L lowCut τ R))
          (L₁ (opAL hτ F z))⟫_ℂ
      rw [adjoint_inner_right, comp_apply, adjoint_inner_left, ← inner_lowCut, inner_opPert,
        coefForm_apply]
      rfl
    rw [e]
    refine besselBound_mono (besselBound_comp_right (besselBound_adjoint h₂) _) ?_
    have : ‖L₁ ∘L opAL hτ F‖ ^ 2 ≤ ‖L₁‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) n₁ 2
    nlinarith [sq_nonneg ‖L₂‖]

end LowHS

/-! ## Section 6: the realised primitives and the three pieces -/

section Pieces

variable {τ R : ℝ} {F : HabFrame}

/-- `‖ℋ_τ‖ ≤ 1`. -/
theorem norm_highCut_le (τ R : ℝ) : ‖highCut τ R‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_proj_apply_le (compl_mul_self (lowCut_mul_self τ R) (lowCut_add_highCut τ R))
      (highCut_adjoint τ R) x

/-- `‖ℒ_τ‖ ≤ 1`. -/
theorem norm_lowCut_le (τ R : ℝ) : ‖lowCut τ R‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_proj_apply_le (lowCut_mul_self τ R) (lowCut_adjoint τ R) x

theorem lowCut_mul_highCut (τ R : ℝ) : lowCut τ R * highCut τ R = 0 := by
  rw [highCut, mul_sub, mul_one, lowCut_mul_self, sub_self]

theorem highCut_mul_lowCut (τ R : ℝ) : highCut τ R * lowCut τ R = 0 := by
  rw [highCut, sub_mul, one_mul, lowCut_mul_self, sub_self]

/-- `ℒ T_g ℋ = ℒ (𝒜ℛ𝒜) ℋ`: the unitary part drops out because `𝒯₀` commutes with `ℒ`. -/
theorem lowCut_opT_highCut (hτ : τ ≠ 0) (F : HabFrame)
    (Rf : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    lowCut τ R * opT hτ F Rf * highCut τ R = lowCut τ R * opPert hτ F Rf * highCut τ R := by
  have h0 : lowCut τ R * opT0L hτ F * highCut τ R = 0 := by
    rw [← opT0_mul_lowCut, mul_assoc, lowCut_mul_highCut, mul_zero]
  change lowCut τ R * (opT0L hτ F + opPert hτ F Rf) * highCut τ R = _
  rw [mul_add, add_mul, h0, zero_add]

/-- `ℋ T_g ℒ = ℋ (𝒜ℛ𝒜) ℒ`. -/
theorem highCut_opT_lowCut (hτ : τ ≠ 0) (F : HabFrame)
    (Rf : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    highCut τ R * opT hτ F Rf * lowCut τ R = highCut τ R * opPert hτ F Rf * lowCut τ R := by
  have h0 : highCut τ R * opT0L hτ F * lowCut τ R = 0 := by
    rw [mul_assoc, opT0_mul_lowCut, ← mul_assoc, highCut_mul_lowCut, zero_mul]
  change highCut τ R * (opT0L hτ F + opPert hτ F Rf) * lowCut τ R = _
  rw [mul_add, add_mul, h0, zero_add]

theorem opT_sub_opT0L (hτ : τ ≠ 0) (F : HabFrame)
    (Rf : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ) :
    opT hτ F Rf - opT0L hτ F = opPert hτ F Rf := by
  change opT0L hτ F + opPert hτ F Rf - opT0L hτ F = _
  rw [add_sub_cancel_left]

/-- **The three pieces from a two-sided low bound** of `opPert ℛ`. -/
theorem besselBound_pieces_of_lowHS (hτ : τ ≠ 0) (F : HabFrame)
    {Rf : HabXDotSp τ F →L⋆[ℂ] HabXDotSp τ F →L[ℂ] ℂ} {M : ℝ}
    (h : LowHS τ R (opPert hτ F Rf) M) :
    BesselBound (lowCut τ R * opT hτ F Rf * highCut τ R) M ∧
      BesselBound (highCut τ R * opT hτ F Rf * lowCut τ R) M ∧
      BesselBound (lowCut τ R * (opT hτ F Rf - opT0L hτ F) * lowCut τ R) M := by
  have hM := besselBound_nonneg h.1
  have nH := norm_highCut_le τ R
  have nL := norm_lowCut_le τ R
  have sH : ‖highCut τ R‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nH
  have sL : ‖lowCut τ R‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nL
  refine ⟨?_, ?_, ?_⟩
  · rw [lowCut_opT_highCut]
    refine besselBound_mono (besselBound_comp_right h.2 (highCut τ R)) ?_
    nlinarith
  · rw [highCut_opT_lowCut, mul_assoc]
    refine besselBound_mono (besselBound_comp_left h.1 (highCut τ R)) ?_
    nlinarith
  · rw [opT_sub_opT0L, mul_assoc]
    refine besselBound_mono (besselBound_comp_left h.1 (lowCut τ R)) ?_
    nlinarith

theorem norm_unitE (i : Fin 3) : ‖unitE i‖ = 1 := by
  simp [unitE]

/-- `τ ballE R / (8π³)`, the bound on `‖k_low‖² = ∫_{lowSet} |p_ζ(2πξ)|⁻¹`. -/
def lowB (τ R : ℝ) : ℝ := τ * ballE R / (8 * π ^ 3)

theorem lowB_nonneg (hτ : 0 < τ) (hR : 0 ≤ R) : 0 ≤ lowB τ R := by
  unfold lowB ballE; positivity

/-- The hypotheses shared by the primitive bounds: `Φ`, `DΦ` realise Schwartz functions, and
`Lφ = η Φ`, `Ld m = η ∂_m Φ` for one smooth compactly supported real cut-off `η`. -/
structure PieceData (τ : ℝ) (F : HabFrame) where
  Φ : HabXDotSp τ F → R3 → ℂ
  DΦ : R3 → HabXDotSp τ F → R3 → ℂ
  hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u
  hD : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ))
  η : R3 → ℝ
  hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η
  hηc : HasCompactSupport η
  Lφ : HabXDotSp τ F →L[ℂ] L2
  Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2
  hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x
  hLd : ∀ i ψ, Ld i ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE i) ψ x

/-- **(prim φ)** `‖c Lφ 𝒜 ℒ‖²_{𝔖₂} ≤ τ ballE R/(8π³) · ∫|c|²η²`. -/
theorem besselBound_Lφ (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F)
    (c : Lp ℂ ∞ (volume : Measure R3)) :
    BesselBound (mulCoef c ∘L (P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R)) (lowB τ R * coefJ c P.η) := by
  have h := besselBound_mulCoef_realise c P.hη.continuous P.hηc (memLp_kLow (F := F) hτ hR)
    (P := P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R)
    (fun v => Lχ_opA_lowCut_ae hτ hR P.hΦ P.hη P.hηc P.hLφ v)
  exact besselBound_mono h (mul_le_mul_of_nonneg_right (norm_kLow_sq_le hτ hR)
    (coefJ_nonneg c _))

/-- **(prim d)** `‖c Ld_i 𝒜 ℒ‖²_{𝔖₂} ≤ (Rτ)² τ ballE R/(8π³) · ∫|c|²η²`. -/
theorem besselBound_Ld (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F) (i : Fin 3)
    (c : Lp ℂ ∞ (volume : Measure R3)) :
    BesselBound (mulCoef c ∘L (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R))
      ((R * τ) ^ 2 * lowB τ R * coefJ c P.η) := by
  have h := besselBound_mulCoef_realise c P.hη.continuous P.hηc
    (memLp_kD (F := F) hτ hR (unitE i))
    (P := P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R)
    (fun v => Ld_opA_lowCut_ae hτ hR (unitE i) (P.hD (unitE i)) P.hη P.hηc (P.hLd i) v)
  refine besselBound_mono h (mul_le_mul_of_nonneg_right ?_ (coefJ_nonneg c _))
  have := norm_kD_sq_le (F := F) hτ hR (unitE i)
  rwa [norm_unitE, mul_one] at this

/-- **The named low-factor quantity** `q(c) = ‖c Lφ 𝒜 ℒ‖²_{𝔖₂} + Σᵢ ‖c Ldᵢ 𝒜 ℒ‖²_{𝔖₂}`
(`hsSq`, exact squared Hilbert–Schmidt norms, for one frame `F` and one `τ`). -/
def lowQ (hτ : 0 < τ) (R : ℝ) (P : PieceData τ F) (c : Lp ℂ ∞ (volume : Measure R3)) : ℝ :=
  hsSq (mulCoef c ∘L (P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R)) +
    ∑ i, hsSq (mulCoef c ∘L (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R))

theorem besselBound_Lφ_lowQ (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F)
    (c : Lp ℂ ∞ (volume : Measure R3)) :
    BesselBound (mulCoef c ∘L (P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R)) (lowQ hτ R P c) :=
  besselBound_mono (besselBound_hsSq (besselBound_Lφ hτ hR P c))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hsSq_nonneg _))

theorem besselBound_Ld_lowQ (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F) (i : Fin 3)
    (c : Lp ℂ ∞ (volume : Measure R3)) :
    BesselBound (mulCoef c ∘L (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R)) (lowQ hτ R P c) := by
  refine besselBound_mono (besselBound_hsSq (besselBound_Ld hτ hR P i c)) ?_
  have h1 := Finset.single_le_sum (f := fun i => hsSq (mulCoef c ∘L
    (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R))) (fun i _ => hsSq_nonneg _) (Finset.mem_univ i)
  have h2 := hsSq_nonneg (mulCoef c ∘L (P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R))
  unfold lowQ
  linarith

/-- `q(c) ≤ (1 + 3(Rτ)²) τ ballE R/(8π³) ∫|c|²η²`. -/
theorem lowQ_le (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F)
    (c : Lp ℂ ∞ (volume : Measure R3)) :
    lowQ hτ R P c ≤ (1 + 3 * (R * τ) ^ 2) * lowB τ R * coefJ c P.η := by
  unfold lowQ
  have h1 := hsSq_le (besselBound_Lφ hτ hR P c)
  have h2 : ∀ i, hsSq (mulCoef c ∘L (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R)) ≤
      (R * τ) ^ 2 * lowB τ R * coefJ c P.η := fun i => hsSq_le (besselBound_Ld hτ hR P i c)
  rw [Fin.sum_univ_three]
  linarith [h2 0, h2 1, h2 2]

theorem lowQ_conjCoef_le (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F)
    (c : Lp ℂ ∞ (volume : Measure R3)) :
    lowQ hτ R P (conjCoef c) ≤ (1 + 3 * (R * τ) ^ 2) * lowB τ R * coefJ c P.η := by
  rw [← coefJ_conjCoef c P.η]
  exact lowQ_le hτ hR P (conjCoef c)

/-- The combination `Ld i + a • Lφ` (`a = ζ_i` or `-ζ̄_i`), against any per-coefficient bound `q`. -/
theorem besselBound_Ld_add_smul_of (hτ : 0 < τ) (P : PieceData τ F) (i : Fin 3)
    (c : Lp ℂ ∞ (volume : Measure R3)) {q : ℝ}
    (hφ : BesselBound (mulCoef c ∘L (P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R)) q)
    (hd : BesselBound (mulCoef c ∘L (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R)) q)
    (a : ℂ) {ζb : ℝ} (ha : ‖a‖ ≤ ζb) :
    BesselBound (mulCoef c ∘L ((P.Ld i + a • P.Lφ) ∘L opAL hτ.ne' F ∘L lowCut τ R))
      (2 * (1 + ζb) ^ 2 * q) := by
  have e : mulCoef c ∘L ((P.Ld i + a • P.Lφ) ∘L opAL hτ.ne' F ∘L lowCut τ R) =
      mulCoef c ∘L (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R) +
        a • (mulCoef c ∘L (P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R)) := by
    ext1 v; simp
  rw [e]
  refine besselBound_mono (besselBound_add hd (besselBound_smul hφ a)) ?_
  have hq := besselBound_nonneg hφ
  have hz : 0 ≤ ζb := (norm_nonneg a).trans ha
  have ha2 : ‖a‖ ^ 2 ≤ ζb ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have := mul_le_mul_of_nonneg_right ha2 hq
  nlinarith

/-- `Σ` of the per-coefficient bound over `r, r̄, G_m, Ḡ_m, V, V̄`. -/
def qTot (q : Lp ℂ ∞ (volume : Measure R3) → ℝ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) : ℝ :=
  q r + q (conjCoef r) + ∑ m, (q (G m) + q (conjCoef (G m))) + q V + q (conjCoef V)

/-- **The Hilbert–Schmidt bound of the three pieces in terms of a per-coefficient bound `q`**:
`48 ((1 + ζ̄)Λ)² · 2(1 + ζ̄)² · qTot q`. -/
def refPiecesMOf (Λ ζb : ℝ) (q : Lp ℂ ∞ (volume : Measure R3) → ℝ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) : ℝ :=
  96 * ((1 + ζb) * Λ) ^ 2 * (1 + ζb) ^ 2 * qTot q r V G

set_option maxHeartbeats 1000000 in
/-- **`opPert (formR ...)` is two-sided low Hilbert–Schmidt**, from any per-coefficient bound `q`
on the two low factors `c Lφ 𝒜 ℒ`, `c Ldᵢ 𝒜 ℒ` (needed for `c ∈ {r, r̄, G_m, Ḡ_m, V, V̄}`). -/
theorem lowHS_formR_of (hτ : 0 < τ) (P : PieceData τ F) (ζ : Fin 3 → ℂ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Λ ζb : ℝ} (hΛφ : ‖P.Lφ‖ ≤ Λ) (hΛd : ∀ i, ‖P.Ld i‖ ≤ Λ) (hζ : ∀ i, ‖ζ i‖ ≤ ζb)
    (q : Lp ℂ ∞ (volume : Measure R3) → ℝ)
    (hqφ : ∀ c, BesselBound (mulCoef c ∘L (P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R)) (q c))
    (hqd : ∀ c i, BesselBound (mulCoef c ∘L (P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R)) (q c)) :
    LowHS τ R (opPert hτ.ne' F (formR ζ r V G P.Lφ P.Ld)) (refPiecesMOf Λ ζb q r V G) := by
  have hz : 0 ≤ ζb := (norm_nonneg _).trans (hζ 0)
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hΛφ
  set Λ2 := ((1 + ζb) * Λ) ^ 2 with hΛ2
  have hΛ2n : 0 ≤ Λ2 := sq_nonneg _
  have nφ : ‖P.Lφ‖ ^ 2 ≤ Λ2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (hΛφ.trans ?_) 2
    nlinarith
  have nd : ∀ i, ‖P.Ld i‖ ^ 2 ≤ Λ2 := fun i => by
    refine pow_le_pow_left₀ (norm_nonneg _) ((hΛd i).trans ?_) 2
    nlinarith
  have ncomb : ∀ i (a : ℂ), ‖a‖ ≤ ζb → ‖P.Ld i + a • P.Lφ‖ ^ 2 ≤ Λ2 := fun i a ha => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖P.Ld i + a • P.Lφ‖ ≤ ‖P.Ld i‖ + ‖a‖ * ‖P.Lφ‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul])
      _ ≤ Λ + ζb * Λ := add_le_add (hΛd i) (mul_le_mul ha hΛφ (norm_nonneg _) hz)
      _ = (1 + ζb) * Λ := by ring
  set Z := 2 * (1 + ζb) ^ 2 with hZ
  have hZ1 : 1 ≤ Z := by nlinarith
  have hq : ∀ c, 0 ≤ q c := fun c => besselBound_nonneg (hqφ c)
  have up : ∀ c, q c ≤ Z * q c := fun c => by nlinarith [hq c]
  -- the three kinds of terms
  have tr : ∀ m, LowHS τ R (opPert hτ.ne' F (coefForm r (P.Ld m + ζ m • P.Lφ)
      (P.Ld m - (starRingEnd ℂ) (ζ m) • P.Lφ))) (Λ2 * (Z * q r + Z * q (conjCoef r))) := by
    intro m
    have e : P.Ld m - (starRingEnd ℂ) (ζ m) • P.Lφ =
        P.Ld m + (-(starRingEnd ℂ (ζ m))) • P.Lφ := by
      ext1 x; simp [sub_eq_add_neg]
    have hc : ‖-(starRingEnd ℂ (ζ m))‖ ≤ ζb := by rw [norm_neg, RCLike.norm_conj]; exact hζ m
    have h' := besselBound_Ld_add_smul_of hτ P m (conjCoef r) (hqφ _) (hqd _ m) _ hc
    rw [← e] at h'
    have h := lowHS_coefForm hτ.ne' r
      (besselBound_Ld_add_smul_of hτ P m r (hqφ r) (hqd r m) (ζ m) (hζ m)) h'
    refine h.mono ?_
    have h1 := ncomb m _ hc
    have h2 := ncomb m _ (hζ m)
    rw [← e] at h1
    have a1 : 0 ≤ Z * q r := by nlinarith [hq r]
    have a2 : 0 ≤ Z * q (conjCoef r) := by nlinarith [hq (conjCoef r)]
    nlinarith [mul_le_mul_of_nonneg_right h1 a1, mul_le_mul_of_nonneg_right h2 a2]
  have tg1 : ∀ m, LowHS τ R (opPert hτ.ne' F (coefForm (G m) (P.Ld m) P.Lφ))
      (Λ2 * (Z * q (G m) + Z * q (conjCoef (G m)))) := by
    intro m
    refine (lowHS_coefForm hτ.ne' (G m) (hqd (G m) m) (hqφ (conjCoef (G m)))).mono ?_
    nlinarith [mul_le_mul_of_nonneg_right nφ (hq (G m)),
      mul_le_mul_of_nonneg_right (nd m) (hq (conjCoef (G m))), up (G m), up (conjCoef (G m))]
  have tg2 : ∀ m, LowHS τ R (opPert hτ.ne' F (coefForm (G m) P.Lφ (P.Ld m)))
      (Λ2 * (Z * q (G m) + Z * q (conjCoef (G m)))) := by
    intro m
    refine (lowHS_coefForm hτ.ne' (G m) (hqφ (G m)) (hqd (conjCoef (G m)) m)).mono ?_
    nlinarith [mul_le_mul_of_nonneg_right (nd m) (hq (G m)),
      mul_le_mul_of_nonneg_right nφ (hq (conjCoef (G m))), up (G m), up (conjCoef (G m))]
  have tv : LowHS τ R (opPert hτ.ne' F (coefForm V P.Lφ P.Lφ))
      (Λ2 * (Z * q V + Z * q (conjCoef V))) := by
    refine (lowHS_coefForm hτ.ne' V (hqφ V) (hqφ (conjCoef V))).mono ?_
    nlinarith [mul_le_mul_of_nonneg_right nφ (hq V),
      mul_le_mul_of_nonneg_right nφ (hq (conjCoef V)), up V, up (conjCoef V)]
  -- assemble
  have hsplit : opPert hτ.ne' F (formR ζ r V G P.Lφ P.Ld) =
      (∑ m, opPert hτ.ne' F (coefForm r (P.Ld m + ζ m • P.Lφ)
          (P.Ld m - (starRingEnd ℂ) (ζ m) • P.Lφ)))
        - (∑ m, (opPert hτ.ne' F (coefForm (G m) (P.Ld m) P.Lφ) +
            opPert hτ.ne' F (coefForm (G m) P.Lφ (P.Ld m))))
        + opPert hτ.ne' F (coefForm V P.Lφ P.Lφ) := by
    rw [formR, opPert_add, opPert_sub, opPert_sum, opPert_sum]
    simp only [opPert_add]
  have hS1 := LowHS.sum Finset.univ fun m (_ : m ∈ Finset.univ) => tr m
  have hS2 := LowHS.sum Finset.univ fun m (_ : m ∈ Finset.univ) => (tg1 m).add (tg2 m)
  have hall := (hS1.sub hS2).add tv
  rw [hsplit]
  refine hall.mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_three]
  rw [refPiecesMOf, qTot, Fin.sum_univ_three, ← hΛ2]
  have e3 : 96 * Λ2 * (1 + ζb) ^ 2 = 48 * Λ2 * Z := by rw [hZ]; ring
  rw [e3]
  push_cast
  have p1 := hq r
  have p2 := hq (conjCoef r)
  have p3 := hq V
  have p4 := hq (conjCoef V)
  have g := fun m => hq (G m)
  have g' := fun m => hq (conjCoef (G m))
  have hZ0 : 0 ≤ Z := by linarith
  have k := mul_nonneg hΛ2n hZ0
  nlinarith [mul_nonneg k p1, mul_nonneg k p2, mul_nonneg k p3, mul_nonneg k p4,
    mul_nonneg k (g 0), mul_nonneg k (g 1), mul_nonneg k (g 2),
    mul_nonneg k (g' 0), mul_nonneg k (g' 1), mul_nonneg k (g' 2)]

/-- **PT3b-4 (sharp form): the three Hilbert–Schmidt bounds in terms of the named low-factor
quantity `lowQ`** (`M = refPiecesMOf Λ ζ̄ (lowQ hτ R P) r V G`). -/
theorem besselBound_refPieces_lowQ (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F)
    (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Λ ζb : ℝ} (hΛφ : ‖P.Lφ‖ ≤ Λ) (hΛd : ∀ i, ‖P.Ld i‖ ≤ Λ) (hζ : ∀ i, ‖ζ i‖ ≤ ζb) :
    BesselBound (lowCut τ R * opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld) * highCut τ R)
        (refPiecesMOf Λ ζb (lowQ hτ R P) r V G) ∧
      BesselBound (highCut τ R * opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld) * lowCut τ R)
        (refPiecesMOf Λ ζb (lowQ hτ R P) r V G) ∧
      BesselBound (lowCut τ R * (opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld) - opT0L hτ.ne' F) *
        lowCut τ R) (refPiecesMOf Λ ζb (lowQ hτ R P) r V G) :=
  besselBound_pieces_of_lowHS hτ.ne' F (lowHS_formR_of hτ P ζ r V G hΛφ hΛd hζ (lowQ hτ R P)
    (besselBound_Lφ_lowQ hτ hR P) (fun c i => besselBound_Ld_lowQ hτ hR P i c))

/-- The total local `L²` mass `∫ (|r|² + Σ|G_m|² + |V|²) η²` of the coefficients. -/
def coefJTot (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    (η : R3 → ℝ) : ℝ :=
  coefJ r η + ∑ m, coefJ (G m) η + coefJ V η

/-- **The explicit Hilbert–Schmidt bound of the three pieces** (crude, per frame):
`192 ((1+ζ̄)Λ)² (1+ζ̄)² (1 + 3(Rτ)²) · τ ballE R/(8π³) · ∫(|r|² + Σ|G_m|² + |V|²)η²`. -/
def refPiecesM (τ R Λ ζb : ℝ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3)) (η : R3 → ℝ) : ℝ :=
  192 * ((1 + ζb) * Λ) ^ 2 * (1 + ζb) ^ 2 * (1 + 3 * (R * τ) ^ 2) * lowB τ R *
    coefJTot r V G η

theorem refPiecesMOf_lowQ_le (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Λ ζb : ℝ} :
    refPiecesMOf Λ ζb (lowQ hτ R P) r V G ≤ refPiecesM τ R Λ ζb r V G P.η := by
  set K := (1 + 3 * (R * τ) ^ 2) * lowB τ R
  have hK : 0 ≤ K := by have := lowB_nonneg hτ hR; positivity
  have hq : qTot (lowQ hτ R P) r V G ≤ 2 * K * coefJTot r V G P.η := by
    rw [qTot, coefJTot, Fin.sum_univ_three, Fin.sum_univ_three]
    have a := lowQ_le hτ hR P r
    have b := lowQ_conjCoef_le hτ hR P r
    have c := lowQ_le hτ hR P V
    have d := lowQ_conjCoef_le hτ hR P V
    have g := fun m => lowQ_le hτ hR P (G m)
    have g' := fun m => lowQ_conjCoef_le hτ hR P (G m)
    simp only [K] at *
    linarith [g 0, g 1, g 2, g' 0, g' 1, g' 2]
  have hc : 0 ≤ 96 * ((1 + ζb) * Λ) ^ 2 * (1 + ζb) ^ 2 := by positivity
  calc refPiecesMOf Λ ζb (lowQ hτ R P) r V G
      = 96 * ((1 + ζb) * Λ) ^ 2 * (1 + ζb) ^ 2 * qTot (lowQ hτ R P) r V G := rfl
    _ ≤ 96 * ((1 + ζb) * Λ) ^ 2 * (1 + ζb) ^ 2 * (2 * K * coefJTot r V G P.η) :=
        mul_le_mul_of_nonneg_left hq hc
    _ = refPiecesM τ R Λ ζb r V G P.η := by simp only [refPiecesM, K]; ring

/-- **PT3b-4: the three Hilbert–Schmidt bounds of `T_g - 𝒮`** for `T_g = opT (formR ...)`:
`BesselBound (ℒ T_g ℋ) M`, `BesselBound (ℋ T_g ℒ) M`, `BesselBound (ℒ (T_g - 𝒯₀) ℒ) M` with
`M = refPiecesM τ R Λ ζ̄ r V G η`, exactly the inputs `h₁ h₂ h₃` of
`W12ReferenceOp3D.exists_refOp_split`. -/
theorem besselBound_refPieces (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F) (ζ : Fin 3 → ℂ)
    (r V : Lp ℂ ∞ (volume : Measure R3)) (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Λ ζb : ℝ} (hΛφ : ‖P.Lφ‖ ≤ Λ) (hΛd : ∀ i, ‖P.Ld i‖ ≤ Λ) (hζ : ∀ i, ‖ζ i‖ ≤ ζb) :
    BesselBound (lowCut τ R * opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld) * highCut τ R)
        (refPiecesM τ R Λ ζb r V G P.η) ∧
      BesselBound (highCut τ R * opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld) * lowCut τ R)
        (refPiecesM τ R Λ ζb r V G P.η) ∧
      BesselBound (lowCut τ R * (opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld) - opT0L hτ.ne' F) *
        lowCut τ R) (refPiecesM τ R Λ ζb r V G P.η) := by
  obtain ⟨h₁, h₂, h₃⟩ := besselBound_refPieces_lowQ hτ hR P ζ r V G hΛφ hΛd hζ
  have hle := refPiecesMOf_lowQ_le hτ hR P r V G (Λ := Λ) (ζb := ζb)
  exact ⟨besselBound_mono h₁ hle, besselBound_mono h₂ hle, besselBound_mono h₃ hle⟩

/-- **Unbundled form** of `besselBound_refPieces`, with the realisation hypotheses as separate
arguments (`Tg := opT hτ.ne' F (formR ζ r V G Lφ Ld)`). -/
theorem besselBound_refPieces' (hτ : 0 < τ) (hR : 0 ≤ R)
    {Φ : HabXDotSp τ F → R3 → ℂ} {DΦ : R3 → HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    (hDΦ : ∀ m u, DΦ m (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {η : R3 → ℝ} (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hηc : HasCompactSupport η)
    {Lφ : HabXDotSp τ F →L[ℂ] L2} {Ld : Fin 3 → HabXDotSp τ F →L[ℂ] L2}
    (hLφ : ∀ ψ, Lφ ψ =ᵐ[volume] fun x => (η x : ℂ) * Φ ψ x)
    (hLd : ∀ m ψ, Ld m ψ =ᵐ[volume] fun x => (η x : ℂ) * DΦ (unitE m) ψ x)
    (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Λ ζb : ℝ} (hΛφ : ‖Lφ‖ ≤ Λ) (hΛd : ∀ i, ‖Ld i‖ ≤ Λ) (hζ : ∀ i, ‖ζ i‖ ≤ ζb) :
    BesselBound (lowCut τ R * opT hτ.ne' F (formR ζ r V G Lφ Ld) * highCut τ R)
        (refPiecesM τ R Λ ζb r V G η) ∧
      BesselBound (highCut τ R * opT hτ.ne' F (formR ζ r V G Lφ Ld) * lowCut τ R)
        (refPiecesM τ R Λ ζb r V G η) ∧
      BesselBound (lowCut τ R * (opT hτ.ne' F (formR ζ r V G Lφ Ld) - opT0L hτ.ne' F) *
        lowCut τ R) (refPiecesM τ R Λ ζb r V G η) :=
  besselBound_refPieces hτ hR ⟨Φ, DΦ, hΦ, hDΦ, η, hη, hηc, Lφ, Ld, hLφ, hLd⟩ ζ r V G hΛφ hΛd hζ

/-- **`T_g - 𝒮` is small plus finite rank** for the `W^{1,2}` form: `exists_refOp_split` with
the three bounds of `besselBound_refPieces` (`δ k ≤ 3 M`). -/
theorem exists_refOp_split_formR (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F)
    (ζ : Fin 3 → ℂ) (r V : Lp ℂ ∞ (volume : Measure R3))
    (G : Fin 3 → Lp ℂ ∞ (volume : Measure R3))
    {Λ ζb : ℝ} (hΛφ : ‖P.Lφ‖ ≤ Λ) (hΛd : ∀ i, ‖P.Ld i‖ ≤ Λ) (hζ : ∀ i, ‖ζ i‖ ≤ ζb)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ F₁ : L2 →L[ℂ] L2, ∃ k : ℕ,
      opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld) -
          refOp hτ.ne' F R (opT hτ.ne' F (formR ζ r V G P.Lφ P.Ld)) = N₁ + F₁ ∧
        ‖N₁‖ ≤ 3 * Real.sqrt δ ∧ RankLe F₁ k ∧ δ * k ≤ 3 * refPiecesM τ R Λ ζb r V G P.η := by
  obtain ⟨h₁, h₂, h₃⟩ := besselBound_refPieces hτ hR P ζ r V G hΛφ hΛd hζ
  obtain ⟨N₁, F₁, k, e, hN, hF, hk⟩ := exists_refOp_split hτ.ne' F R _ hδ h₁ h₂ h₃
  exact ⟨N₁, F₁, k, e, hN, hF, by linarith⟩

end Pieces

end MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
