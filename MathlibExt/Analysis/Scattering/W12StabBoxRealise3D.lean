/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
import Mathlib

/-!
# Explicit operator norm of the CGO realisation maps (CAL-STAB-ROUGH-W12, SB4 slice 3c, R3a)

In RC1 the operator norms of the realisation maps `Lφ 𝒜`, `Ld_m 𝒜` (`Ẋ^{1/2}_ζ`-to-`L²` maps
`ψ ↦ η Φ ψ`, `ψ ↦ η ∂_m Φ ψ` composed with `𝒜 : L² ≅ Ẋ^{1/2}_ζ`) enter only as a hypothesis `Λ`
(`W12RefPiecesHS3D.besselBound_refPieces`). This file makes them explicit for a cut-off
`|η| ≤ 1`, `R ≥ 4`, by the split `1 = ℒ_τ + ℋ_τ` (`lowCut`, `highCut`):

* low frequencies: the Hilbert–Schmidt bounds `besselBound_Lφ`, `besselBound_Ld` with the
  coefficient `c = 1` (`oneCoef`), and `HS ⇒ operator norm` (`norm_le_sqrt_of_besselBound`);
* high frequencies: `|p_ζ(2πξ)|^{-1/2} ≤ √2/(Rτ)` (`W12TailHS3D.norm_wInvSqrt_le`) for `Lφ`, and
  `2π|ξ| |p_ζ(2πξ)|^{-1/2} ≤ √2` (`norm_freq_mul_wInvSqrt_le`) for `Ld_m`, tested on Schwartz
  functions through the dual elements of `W12TailHS3D.inner_Lχ_opA` and
  `W12RefPiecesHS3D.inner_Ld_opA` (so no `∇η` term appears).

## Main results

* `norm_Lφ_opAL_le : ‖Lφ 𝒜‖ ≤ √(lowB τ R · ∫η²) + √2/(Rτ)`;
* `norm_Ld_opAL_le : ‖Ld_m 𝒜‖ ≤ Rτ √(lowB τ R · ∫η²) + √2`,

with `lowB τ R = τ · ballE R/(8π³)`. So `‖Lφ 𝒜‖ = O(τ^{1/2})` and `‖Ld_m 𝒜‖ = O(τ^{3/2})`
for fixed `R`: one power of `τ` above the Haberman–Tataru operator bounds, the price of the
Hilbert–Schmidt route on the low ball (see `cal-stab-rough-w12/sb4c-r3/PAPER_CHECK_R3.md`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12StabBoxRealise3D

open MeasureTheory Real Set FourierTransform ContinuousLinearMap RCLike SchwartzMap LineDeriv
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate SchwartzMap

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGORealise3D
open MathlibExt.Analysis.Scattering.W12ConvolutionFinal3D
open MathlibExt.Analysis.Scattering.W12PartialInverseOps3D
open MathlibExt.Analysis.Scattering.W12TailHS3D
open MathlibExt.Analysis.Scattering.W12RefPiecesHS3D
open MathlibExt.Analysis.InnerProductSpace.HSRankBound
open MathlibExt.Analysis.InnerProductSpace.HSCalculus

local notation "R3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp ℂ 2 (volume : Measure R3)

/-! ## Section 1: Hilbert–Schmidt bounds the operator norm -/

section HS

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
/-- **`‖A‖ ≤ ‖A‖_{𝔖₂}`**: a Bessel bound `M` bounds the operator norm by `√M`. -/
theorem norm_le_sqrt_of_besselBound {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) :
    ‖A‖ ≤ √M := by
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
  have hon : Orthonormal 𝕜 (fun _ : Fin 1 => u) :=
    ⟨fun _ => hu, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have h := hA 1 _ hon
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have hAu : ‖A u‖ ≤ √M := by
    have := Real.abs_le_sqrt h
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hAx : ‖A x‖ = ‖x‖ * ‖A u‖ := by
    rw [hu_def, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hn), ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  rw [hAx, mul_comm]
  exact mul_le_mul_of_nonneg_right hAu hn.le

end HS

/-! ## Section 2: the unit coefficient -/

section One

/-- The `L^∞` coefficient `1`. -/
def oneCoef : Lp ℂ ∞ (volume : Measure R3) := (memLp_top_const (1 : ℂ)).toLp _

theorem coeFn_oneCoef : (oneCoef : R3 → ℂ) =ᵐ[volume] fun _ => (1 : ℂ) :=
  (memLp_top_const (1 : ℂ)).coeFn_toLp

theorem mulCoef_oneCoef (f : L2) : mulCoef oneCoef f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulCoef oneCoef f, coeFn_oneCoef] with x a b
  rw [a, b, one_mul]

theorem mulCoef_oneCoef_comp {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (A : X →L[ℂ] L2) : mulCoef oneCoef ∘L A = A := by
  ext1 z
  rw [comp_apply, mulCoef_oneCoef]

theorem coefJ_oneCoef (η : R3 → ℝ) : coefJ oneCoef η = ∫ x, η x ^ 2 := by
  unfold coefJ
  refine integral_congr_ae ?_
  filter_upwards [coeFn_oneCoef] with x hx
  rw [hx, norm_one, one_pow, one_mul]

end One

/-! ## Section 3: the high-frequency weights -/

section Weight

variable {τ R : ℝ} {F : HabFrame}

/-- **`2π|ξ| |p_ζ(2πξ)|^{-1/2} ≤ √2` off the low ball** (`R ≥ 4`), from `|p_ζ(k)| ≥ |k|²/2` for
`|k| ≥ 4τ`. -/
theorem norm_freq_mul_wInvSqrt_le (hτ : 0 < τ) (hR : 4 ≤ R) {ξ : R3}
    (hξ : ξ ∉ W12TailHS3D.lowSet τ R) :
    2 * π * ‖ξ‖ * ‖wInvSqrt (habWDot τ F) ξ‖ ≤ √2 := by
  simp only [W12TailHS3D.lowSet, mem_ofPred_eq, not_le] at hξ
  have hRτ : 0 < R * τ := mul_pos (by linarith) hτ
  have hk : 4 * τ ≤ ‖freq ξ‖ := by rw [norm_freq]; nlinarith
  have h := half_norm_sq_le_norm_habSym hτ.le F hk
  rw [norm_freq] at h
  have ha : 0 < 2 * π * ‖ξ‖ := hRτ.trans hξ
  have hW : 0 < habWDot τ F ξ := by
    unfold habWDot
    have : 0 < (2 * π * ‖ξ‖) ^ 2 / 2 := by positivity
    linarith
  rw [wInvSqrt, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hW.le _),
    Real.rpow_neg hW.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    div_le_iff₀ (Real.sqrt_pos.2 hW), ← Real.sqrt_mul (by norm_num)]
  have hsq : (2 * π * ‖ξ‖) ^ 2 ≤ 2 * habWDot τ F ξ := by unfold habWDot; linarith
  have := Real.abs_le_sqrt hsq
  rwa [abs_of_pos ha] at this

end Weight

/-! ## Section 4: high-frequency operator bounds -/

section High

variable {τ R : ℝ} {F : HabFrame}

/-- **`‖Lχ 𝒜 ℋ_τ z‖ ≤ √2/(Rτ) ‖z‖`** for a realisation `Lχ ψ = χ Φ ψ`, `|χ| ≤ 1`, `R ≥ 4`
(the `hf` step of `W12TailHS3D.norm_tailUstar_highCut_le`, without the coefficient). -/
theorem norm_Lχ_opA_highCut_le (hτ : 0 < τ) (hR : 4 ≤ R) {Φ : HabXDotSp τ F → R3 → ℂ}
    (hΦ : ∀ u, Φ (habEmbedDot τ F u) =ᵐ[volume] ⇑u)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1)
    {Lχ : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Lχ ψ =ᵐ[volume] fun x => (χ x : ℂ) * Φ ψ x)
    (z : L2) :
    ‖Lχ (opA hτ.ne' F (highCut τ R z))‖ ≤ √2 / (R * τ) * ‖z‖ := by
  have hRτ : 0 < R * τ := mul_pos (by linarith) hτ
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
    by_cases hl : ξ ∈ W12TailHS3D.lowSet τ R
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

/-- **`‖Ld 𝒜 ℋ_τ z‖ ≤ √2 ‖z‖`** for a derivative realisation `Ld ψ = χ ∂_m Φ ψ`, `‖m‖ ≤ 1`,
`|χ| ≤ 1`, `R ≥ 4`: the dual element is `-𝓕(∂_m(χθ)) |p_ζ|^{-1/2}` and
`|2π⟨ξ, m⟩| |p_ζ(2πξ)|^{-1/2} ≤ √2` off the low ball. -/
theorem norm_Ld_opA_highCut_le (hτ : 0 < τ) (hR : 4 ≤ R) {m : R3} (hm : ‖m‖ ≤ 1)
    {DΦ : HabXDotSp τ F → R3 → ℂ}
    (hD : ∀ u, DΦ (habEmbedDot τ F u) =ᵐ[volume] ⇑(∂_{m} u : 𝓢(R3, ℂ)))
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχ1 : ∀ x, |χ x| ≤ 1)
    {Ld : HabXDotSp τ F →L[ℂ] L2} (hL : ∀ ψ, Ld ψ =ᵐ[volume] fun x => (χ x : ℂ) * DΦ ψ x)
    (z : L2) :
    ‖Ld (opA hτ.ne' F (highCut τ R z))‖ ≤ √2 * ‖z‖ := by
  refine norm_le_of_inner_schwartz (by positivity) fun θ => ?_
  rw [inner_Ld_opA hτ m hD hχ hχc hL θ]
  set G := dualElemD hτ F m hχ hχc θ
  set mc := mulCoef (lowInd τ R)
  have hFH : (𝓕 (highCut τ R z) : L2) = 𝓕 z - mc (𝓕 z) := by
    have hz : highCut τ R z = z - lowCut τ R z := by simp [highCut]
    rw [fourier_eq_lie, fourier_eq_lie, hz, map_sub, lowCut_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hG : ⟪G, (𝓕 (highCut τ R z) : L2)⟫_ℂ = ⟪G - mc G, (𝓕 z : L2)⟫_ℂ := by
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
  have hGm : ‖G - mc G‖ ≤ √2 * ‖(𝓕 w : 𝓢(R3, ℂ)).toLp 2 (volume : Measure R3)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub G (mc G), coeFn_mulCoef (lowInd τ R) G, coeFn_lowInd τ R,
      coeFn_dualElemD hτ F m hχ hχc θ, SchwartzMap.coeFn_toLp (𝓕 w) 2 volume] with ξ a b c d e
    rw [a, Pi.sub_apply, b, c, d, e]
    by_cases hl : ξ ∈ W12TailHS3D.lowSet τ R
    · simp only [lowIndFn, Set.indicator_of_mem hl, Pi.one_apply, one_mul, sub_self,
        norm_zero]
      positivity
    · simp only [lowIndFn, Set.indicator_of_notMem hl, zero_mul, sub_zero, norm_neg, norm_mul]
      rw [fourier_lineDeriv_apply w m ξ]
      have hn : ‖(2 * π * Complex.I : ℂ) * (((inner ℝ ξ m : ℝ) : ℂ) * (𝓕 w : 𝓢(R3, ℂ)) ξ)‖ =
          2 * π * |inner ℝ ξ m| * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
        norm_num
        ring
      rw [hn]
      have hi : |inner ℝ ξ m| ≤ ‖ξ‖ :=
        (abs_real_inner_le_norm ξ m).trans (mul_le_of_le_one_right (norm_nonneg _) hm)
      have hwt := norm_freq_mul_wInvSqrt_le (F := F) hτ hR hl
      have hf0 := norm_nonneg ((𝓕 w : 𝓢(R3, ℂ)) ξ)
      have hw0 := norm_nonneg (wInvSqrt (habWDot τ F) ξ)
      calc 2 * π * |inner ℝ ξ m| * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ * ‖wInvSqrt (habWDot τ F) ξ‖
          ≤ 2 * π * ‖ξ‖ * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ * ‖wInvSqrt (habWDot τ F) ξ‖ := by
            gcongr
        _ = (2 * π * ‖ξ‖ * ‖wInvSqrt (habWDot τ F) ξ‖) * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ := by ring
        _ ≤ √2 * ‖(𝓕 w : 𝓢(R3, ℂ)) ξ‖ := by gcongr
  rw [hFw] at hGm
  calc ‖G - mc G‖ * ‖z‖ ≤ (√2 * ‖θ.toLp 2 (volume : Measure R3)‖) * ‖z‖ := by
        gcongr
        exact hGm.trans (by gcongr)
    _ = √2 * ‖z‖ * ‖θ.toLp 2 (volume : Measure R3)‖ := by ring

end High

/-! ## Section 5: the realisation operator norms -/

section Realise

variable {τ R : ℝ} {F : HabFrame}

theorem comp_opAL_split (hτ : 0 < τ) (L : HabXDotSp τ F →L[ℂ] L2) :
    L ∘L opAL hτ.ne' F = L ∘L opAL hτ.ne' F ∘L lowCut τ R + L ∘L opAL hτ.ne' F ∘L highCut τ R := by
  ext1 z
  simp only [add_apply, comp_apply, highCut, sub_apply, map_sub]
  abel

/-- Low part of `Lφ 𝒜`: `‖Lφ 𝒜 ℒ_τ‖ ≤ √(lowB τ R · ∫η²)`. -/
theorem norm_Lφ_opAL_lowCut_le (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F) :
    ‖P.Lφ ∘L opAL hτ.ne' F ∘L lowCut τ R‖ ≤ √(lowB τ R * ∫ x, P.η x ^ 2) := by
  have h := norm_le_sqrt_of_besselBound (besselBound_Lφ hτ hR P oneCoef)
  rwa [coefJ_oneCoef, mulCoef_oneCoef_comp] at h

/-- Low part of `Ld_i 𝒜`: `‖Ld_i 𝒜 ℒ_τ‖ ≤ Rτ √(lowB τ R · ∫η²)`. -/
theorem norm_Ld_opAL_lowCut_le (hτ : 0 < τ) (hR : 0 ≤ R) (P : PieceData τ F) (i : Fin 3) :
    ‖P.Ld i ∘L opAL hτ.ne' F ∘L lowCut τ R‖ ≤ R * τ * √(lowB τ R * ∫ x, P.η x ^ 2) := by
  have h := norm_le_sqrt_of_besselBound (besselBound_Ld hτ hR P i oneCoef)
  rw [coefJ_oneCoef, mulCoef_oneCoef_comp, mul_assoc, Real.sqrt_mul' _
    (mul_nonneg (lowB_nonneg hτ hR) (integral_nonneg fun x => sq_nonneg (P.η x))),
    Real.sqrt_sq (by positivity)] at h
  exact h

/-- High part of `Lφ 𝒜`: `‖Lφ 𝒜 ℋ_τ‖ ≤ √2/(Rτ)`. -/
theorem norm_Lφ_opAL_highCut_le (hτ : 0 < τ) (hR : 4 ≤ R) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1) :
    ‖P.Lφ ∘L opAL hτ.ne' F ∘L highCut τ R‖ ≤ √2 / (R * τ) := by
  have hRτ : 0 < R * τ := mul_pos (by linarith) hτ
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  exact norm_Lχ_opA_highCut_le hτ hR P.hΦ P.hη P.hηc hη1 P.hLφ z

/-- High part of `Ld_i 𝒜`: `‖Ld_i 𝒜 ℋ_τ‖ ≤ √2`. -/
theorem norm_Ld_opAL_highCut_le (hτ : 0 < τ) (hR : 4 ≤ R) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1) (i : Fin 3) :
    ‖P.Ld i ∘L opAL hτ.ne' F ∘L highCut τ R‖ ≤ √2 := by
  refine opNorm_le_bound _ (by positivity) fun z => ?_
  exact norm_Ld_opA_highCut_le hτ hR (norm_unitE i).le (P.hD (unitE i)) P.hη P.hηc hη1
    (P.hLd i) z

/-- **R3a, value realisation.** `‖Lφ 𝒜‖ ≤ √(lowB τ R · ∫η²) + √2/(Rτ)` for `|η| ≤ 1`, `R ≥ 4`. -/
theorem norm_Lφ_opAL_le (hτ : 0 < τ) (hR : 4 ≤ R) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1) :
    ‖P.Lφ ∘L opAL hτ.ne' F‖ ≤ √(lowB τ R * ∫ x, P.η x ^ 2) + √2 / (R * τ) := by
  rw [comp_opAL_split (R := R) hτ]
  exact (norm_add_le _ _).trans (add_le_add (norm_Lφ_opAL_lowCut_le hτ (by linarith) P)
    (norm_Lφ_opAL_highCut_le hτ hR P hη1))

/-- **R3a, derivative realisation.** `‖Ld_i 𝒜‖ ≤ Rτ √(lowB τ R · ∫η²) + √2` for `|η| ≤ 1`,
`R ≥ 4`. -/
theorem norm_Ld_opAL_le (hτ : 0 < τ) (hR : 4 ≤ R) (P : PieceData τ F)
    (hη1 : ∀ x, |P.η x| ≤ 1) (i : Fin 3) :
    ‖P.Ld i ∘L opAL hτ.ne' F‖ ≤ R * τ * √(lowB τ R * ∫ x, P.η x ^ 2) + √2 := by
  rw [comp_opAL_split (R := R) hτ]
  exact (norm_add_le _ _).trans (add_le_add (norm_Ld_opAL_lowCut_le hτ (by linarith) P i)
    (norm_Ld_opAL_highCut_le hτ hR P hη1 i))

end Realise

end MathlibExt.Analysis.Scattering.W12StabBoxRealise3D
