/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D

/-!
# Gradient multiplier bound for the Helmholtz Faddeev–Hähner resolvent (3D)

Rung R1b of HELMHOLTZ-INCREASING-STAB-3D (plan: `helmholtz-incr-stab-3d/PLAN.md` §5).

`CGOProductsCompleteness3D` bounds the periodic Faddeev resolvent `G_{ζ,b}` on `L²(𝕋³)` by
`L / (2πc)`, uniformly in the wavenumber `k` (`ζ · ζ = k²`). The weak `H¹` theory of the boundary
problem also needs the **gradient** of `G_{ζ,b} f`, i.e. the multiplier `|ν_n| / |λ_n(ζ, b)|` with
`ν_n = ν_L(n)` the shifted frequency. This file proves the explicit pointwise bound

  `|ν_n|² ‖λ_n⁻¹‖² ≤ 16 (L / 2π)² + 16 (β² + k²) (L / (2π c))²`

for `ζ · ζ = k²`, `Im ζ = β b₂`, `ζ` admissible at level `c`, by the far/near split of
`FaddeevLatticeSum3D`: far from the characteristic sphere (`16(β² + k²) ≤ |ν|²`) the real part
gives `‖λ_n‖ ≥ |ν|²/2`; near it the imaginary part gives `‖λ_n‖ ≥ 2πc/L` and `|ν|² < 16(β² + k²)`.

The bound is polynomial in `k` and in `|β|/c`; for the CGO directions of `cgoFrame ξ`
(`c = s`, `β² = s² + ‖ξ‖²/4`) it is `16 (L/2π)² (1 + (s² + ‖ξ‖²/4 + k²)/s²)`.

## Main results

* `normSq_shiftedFreq_mul_inv_normSq_faddeevEigG_le`: the pointwise multiplier bound.
* `gradMult`: the explicit bound, and `gradMult_nonneg`.
* `norm_I_shiftedFreq_mul_inv_faddeevEigG_le`: componentwise form `‖i νⱼ λ_n⁻¹‖ ≤ √gradMult`.
* `gradCoeffOp`, `gradCoeffOp_apply_and_norm_le`: Fourier coefficients of `∂ⱼ G_{ζ,b} f` and
  `‖∂ⱼ G_{ζ,b} f‖ ≤ √gradMult · ‖f‖`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND
open MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D

/-- The explicit gradient multiplier bound `16 (L/2π)² + 16 (β² + k²) (L/(2πc))²`. -/
def gradMult (L k β c : ℝ) : ℝ :=
  16 * (L / (2 * Real.pi)) ^ 2 + 16 * (β ^ 2 + k ^ 2) * (L / (2 * Real.pi * c)) ^ 2

theorem gradMult_nonneg (L k β c : ℝ) : 0 ≤ gradMult L k β c := by
  unfold gradMult; positivity

/-- **Pointwise gradient multiplier bound** for the frame-general Faddeev symbol at
`ζ · ζ = k²`: `|ν_n|² ‖λ_n⁻¹‖² ≤ gradMult L k β c`, where `|ν_n|² = Σⱼ ν_L(n)ⱼ²`. -/
theorem normSq_shiftedFreq_mul_inv_normSq_faddeevEigG_le {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (him : ζ.im = β • b 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    (∑ j : Fin 3, shiftedFreq L n j ^ 2) * (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤
      gradMult L k β c := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc := h.pos
  have hQ := quarter_le_shiftedRadSq n
  set S := (2 * Real.pi / L) ^ 2 * shiftedRadSq n with hSdef
  have hsum : ∑ j : Fin 3, shiftedFreq L n j ^ 2 = S := by
    rw [sum_sq_shiftedFreq]; rfl
  rw [hsum]
  have hS : 0 < S := by
    have : 0 < shiftedRadSq n := by linarith
    positivity
  have hT1 : 0 ≤ 16 * (L / (2 * Real.pi)) ^ 2 := by positivity
  have hT2 : 0 ≤ 16 * (β ^ 2 + k ^ 2) * (L / (2 * Real.pi * c)) ^ 2 := by positivity
  rcases le_or_gt (16 * (β ^ 2 + k ^ 2)) S with hfar | hnear
  · -- far: `Re λ_n ≥ S / 2`, so `S ‖λ_n‖⁻² ≤ 4 / S ≤ 16 (L/2π)²`
    have hAsum := sum_sq_inner_re ζ b hζ him
    have hCS := sq_sum3_mul_le (fun j => ⟪ζ.re, b j⟫) (fun j => shiftedFreq L n j)
    rw [hAsum, sum_sq_shiftedFreq] at hCS
    change _ ≤ (β ^ 2 + k ^ 2) * S at hCS
    have hre := half_le_add_two_mul (by positivity) hCS hfar
    rw [← faddeevEigG_re'] at hre
    have h4 := inv_normSq_le_of_re hS hre
    have hSlow : (2 * Real.pi / L) ^ 2 / 4 ≤ S := by
      rw [hSdef]
      have : 0 < (2 * Real.pi / L) ^ 2 := by positivity
      nlinarith
    calc S * (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹
        ≤ S * (4 * (S ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h4 hS.le
      _ = 4 / S := by field_simp
      _ ≤ 4 / ((2 * Real.pi / L) ^ 2 / 4) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hSlow
      _ = 16 * (L / (2 * Real.pi)) ^ 2 := by field_simp; ring
      _ ≤ gradMult L k β c := by unfold gradMult; linarith
  · -- near: `‖λ_n‖⁻¹ ≤ L / (2πc)` and `S < 16 (β² + k²)`
    have hinv := norm_inv_faddeevEigG_le h hL n
    rw [norm_inv] at hinv
    have hsq : (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤ (L / (2 * Real.pi * c)) ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hinv 2
    calc S * (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹
        ≤ (16 * (β ^ 2 + k ^ 2)) * (L / (2 * Real.pi * c)) ^ 2 :=
          mul_le_mul hnear.le hsq (by positivity) (by positivity)
      _ ≤ gradMult L k β c := by unfold gradMult; linarith

/-- Componentwise form: `‖i ν_L(n)ⱼ λ_n⁻¹‖ ≤ √(gradMult L k β c)` for each direction `j`. -/
theorem norm_I_shiftedFreq_mul_inv_faddeevEigG_le {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (him : ζ.im = β • b 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (j : Fin 3) (n : Fin 3 → ℤ) :
    ‖Complex.I * ((shiftedFreq L n j : ℝ) : ℂ) * (faddeevEigG ζ b L n)⁻¹‖ ≤
      Real.sqrt (gradMult L k β c) := by
  have hmain := normSq_shiftedFreq_mul_inv_normSq_faddeevEigG_le hζ him h hL n
  have hj : shiftedFreq L n j ^ 2 ≤ ∑ i : Fin 3, shiftedFreq L n i ^ 2 :=
    Finset.single_le_sum (f := fun i => shiftedFreq L n i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  have hlam : 0 ≤ (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ := by positivity
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_inv]
  apply Real.le_sqrt_of_sq_le
  calc (|shiftedFreq L n j| * ‖faddeevEigG ζ b L n‖⁻¹) ^ 2
      = shiftedFreq L n j ^ 2 * (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ := by
        rw [mul_pow, sq_abs, inv_pow]
    _ ≤ (∑ i : Fin 3, shiftedFreq L n i ^ 2) * (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hj hlam
    _ ≤ gradMult L k β c := hmain

/-- **Gradient of the periodic resolvent, on Fourier coefficients:** the `ℓ²(ℤ³)` operator
`f̂ ↦ (i ν_L(n)ⱼ λ_n⁻¹ f̂_n)_n`, i.e. the Fourier coefficients of `∂ⱼ (G_{ζ,b} f)` in the
shifted frame. -/
def gradCoeffOp {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {k β c : ℝ}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) (j : Fin 3) : l2Z3 →L[ℂ] l2Z3 :=
  l2Z3DiagCLM (fun n => Complex.I * ((shiftedFreq L n j : ℝ) : ℂ) * (faddeevEigG ζ b L n)⁻¹)
    (Real.sqrt_nonneg _) (norm_I_shiftedFreq_mul_inv_faddeevEigG_le hζ him h hL j)

/-- **Explicit gradient bound for the Helmholtz Faddeev resolvent, uniform in nothing but
`gradMult`:** `‖∂ⱼ G_{ζ,b} f‖ ≤ √(16 (L/2π)² + 16 (β² + k²) (L/(2πc))²) ‖f‖` on Fourier
coefficients, and the coefficients are `i ν_L(n)ⱼ` times those of `G_{ζ,b} f`. -/
theorem gradCoeffOp_apply_and_norm_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {k β c : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (j : Fin 3) (f : L2Torus3) :
    (∀ n, gradCoeffOp hζ him h hL j ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f) n =
      Complex.I * ((shiftedFreq L n j : ℝ) : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (faddeevTorusOpG ζ b h hL f) n) ∧
    ‖gradCoeffOp hζ him h hL j ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)‖ ≤
      Real.sqrt (gradMult L k β c) * ‖f‖ := by
  refine ⟨fun n => ?_, ?_⟩
  · rw [faddeevTorusOpG_repr h hL f n]
    change Complex.I * ((shiftedFreq L n j : ℝ) : ℂ) * (faddeevEigG ζ b L n)⁻¹ *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n = _
    ring
  · calc ‖gradCoeffOp hζ him h hL j ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)‖
        ≤ ‖gradCoeffOp hζ him h hL j‖ * ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.sqrt (gradMult L k β c) * ‖f‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (norm_l2Z3DiagCLM_le _ _ _) (norm_nonneg _)

end MathlibExt.Analysis.Scattering.HelmholtzCGOGradient3D
