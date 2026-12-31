/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-!
# Frozen launch-slope coercivity in the norm dual to `H¹` (BR-11g, cheapest piece)

`LensCapCoercivity` (BR-11e, `LensCapCarlemanInjectivity3D`) asks for
`c h^k (∫ u φ)² ≤ ‖φ‖²_{H¹} ⟨A_h u, u⟩`, a lower bound in the norm DUAL to `H¹`.
`BasePointCutoffFrozenEllipticity3D` (BR-11f) proves, for the frozen operator `launchOp`, a lower
bound in `H^{-1/2}`: `Re ⟨f, N f⟩ ≥ c ∫ |𝓕 f|² / ⟨ξ⟩`. This file supplies the step between the
two norms, and so puts the frozen result in the shape of the cap hypothesis.

## Main results

* `integral_norm_sq_mul_fourier_le`: `∫ ‖ξ‖² |𝓕 φ|² ≤ 3 / (4 π²) ∫ ‖Dφ‖²`, by Plancherel for each
  partial derivative.
* `norm_integral_conj_mul_sq_le`: `|∫ φ̄ f|² ≤ (∫ |𝓕 f|² / ⟨ξ⟩) (‖φ‖²_{L²} + ‖Dφ‖²_{L²})` for
  Schwartz `f, φ` (Cauchy-Schwarz with the weight `⟨ξ⟩ = √(1 + ‖ξ‖²)`, and `⟨ξ⟩ ≤ 1 + ‖ξ‖²`).
* `exists_launch_cutoff_coercive`: with BR-11f's cut-off, for all bendings and frames,
  `c |∫ φ̄ f|² ≤ (‖φ‖²_{L²} + ‖Dφ‖²_{L²}) Re ⟨f, N f⟩`, `c = gaussConst α₀ / 2 / √(1 + |A|²)`.
  This has the shape of `LensCapCoercivity` with `k = 0`, for the FROZEN operator and in the
  scaled variables. Undoing the scaling (depth by `h`, level sets by `√h`) changes `dx`, `‖Dφ‖²`
  and the pairing by powers of `h`, so on a cap the exponent `k` would not be `0`.

The pairing is really `H^{-1/2} × H^{1/2}`; it is stated with the larger norm `H¹` because that is
the norm of `LensCapCoercivity`. The factor `3` in the first result is not optimal.

## What is not proved

`LensCapCoercivity` is NOT proved in this file. (For the Euclidean metric it is proved later, in
`FlatCapCoercivity3D`, `lensCapCoercivity_euclid`.) Missing here, as priced in the open check:
the identification of `capForm` with line integrals in the Euclidean case, the
rescaling of the cap (depth by `h`, level sets by `√h`), the localisation to boxes with the
comparison of the cap operator with frozen ones (the level sets of the depth are spheres, so there
is no global frame), and the passage from Schwartz functions to bounded measurable ones. Here `f`
and `φ` are Schwartz, `t` runs over `ℝ` and there is no cap.

## References

No mathematical novelty is claimed: this is Plancherel and Cauchy-Schwarz.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120 (arXiv:1210.2084), Section 3.
* A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of convexity*,
  arXiv:2012.14307, Section 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D

open MeasureTheory SchwartzMap
open scoped FourierTransform ComplexConjugate Real LineDeriv ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-- Square-root trick: `X ≤ (t A + B / t) / 2` for all `t > 0` gives `X² ≤ A B`. -/
theorem sq_le_mul_of_forall_le {X A B : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2) : X ^ 2 ≤ A * B := by
  by_contra hc
  push Not at hc
  have hX0 : 0 < X := by
    rcases hX.lt_or_eq with h' | h'
    · exact h'
    · subst h'; nlinarith [mul_nonneg hA hB]
  rcases hA.lt_or_eq with hA' | hA'
  · have := h (X / A) (div_pos hX0 hA')
    have e : X / A * A = X := div_mul_cancel₀ X hA'.ne'
    rw [e, div_div_eq_mul_div] at this
    have h2 : X ≤ B * A / X := by linarith
    rw [le_div_iff₀ hX0] at h2
    nlinarith
  · subst hA'
    have := h ((B + 1) / X) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div] at this
    have h3 : B * X / (B + 1) ≤ X := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

theorem fourier_lineDeriv_eq (φ : 𝓢(E3, ℂ)) (m : E3) (ξ : E3) :
    𝓕 (∂_{m} φ : 𝓢(E3, ℂ)) ξ = (2 * π * Complex.I) * (inner ℝ ξ m : ℂ) * 𝓕 φ ξ := by
  rw [fourier_lineDerivOp_eq]
  have : (inner ℝ · m).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  simp [smulLeftCLM_apply_apply this]
  ring

theorem integrable_norm_sq (g : 𝓢(E3, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) :=
  (g.memLp 2).integrable_norm_pow two_ne_zero

theorem integrable_norm_fderiv_sq (φ : 𝓢(E3, ℂ)) :
    Integrable (fun x => ‖fderiv ℝ φ x‖ ^ 2) := by
  simpa using ((fderivCLM ℝ E3 ℂ φ).memLp 2).integrable_norm_pow two_ne_zero

theorem norm_sq_eq_sum (ξ : E3) :
    ‖ξ‖ ^ 2 = ∑ i, (inner ℝ ξ (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_single_right]

/-- The frequency moment of `|𝓕 φ|²` is the energy of the gradient: Plancherel for each partial
derivative. -/
theorem integral_norm_sq_mul_fourier_le (φ : 𝓢(E3, ℂ)) :
    ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 φ ξ‖ ^ 2 ≤ 3 / (4 * π ^ 2) * ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
  set e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ)
  have hpt : ∀ ξ, ‖ξ‖ ^ 2 * ‖𝓕 φ ξ‖ ^ 2 =
      ∑ i, 1 / (4 * π ^ 2) * ‖𝓕 (∂_{e i} φ : 𝓢(E3, ℂ)) ξ‖ ^ 2 := by
    intro ξ
    rw [norm_sq_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fourier_lineDeriv_eq, norm_mul, norm_mul, mul_pow, mul_pow]
    have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      simp [abs_of_pos Real.pi_pos]
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hPl : ∀ i, ∫ ξ, ‖𝓕 (∂_{e i} φ : 𝓢(E3, ℂ)) ξ‖ ^ 2 = ∫ x, ‖(∂_{e i} φ : 𝓢(E3, ℂ)) x‖ ^ 2 :=
    fun i => integral_norm_sq_fourier _
  have hle : ∀ i, ∫ x, ‖(∂_{e i} φ : 𝓢(E3, ℂ)) x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
    intro i
    refine integral_mono (integrable_norm_sq _) (integrable_norm_fderiv_sq φ) fun x => ?_
    simp only [lineDerivOp_apply_eq_fderiv]
    have := (fderiv ℝ φ x).le_opNorm (e i)
    have he : ‖e i‖ = 1 := by simp [e]
    rw [he, mul_one] at this
    gcongr
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (integrable_norm_sq _).const_mul _]
  simp_rw [integral_const_mul, hPl]
  calc ∑ i, 1 / (4 * π ^ 2) * ∫ x, ‖(∂_{e i} φ : 𝓢(E3, ℂ)) x‖ ^ 2
      ≤ ∑ _i : Fin 3, 1 / (4 * π ^ 2) * ∫ x, ‖fderiv ℝ φ x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (by positivity)
    _ = _ := by simp; ring

/-- The weight `⟨ξ⟩ = √(1 + ‖ξ‖²)`. -/
def jbr (ξ : E3) : ℝ := √(1 + ‖ξ‖ ^ 2)

theorem one_le_jbr (ξ : E3) : 1 ≤ jbr ξ := by
  unfold jbr; rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖ξ‖]

theorem jbr_le (ξ : E3) : jbr ξ ≤ 1 + ‖ξ‖ ^ 2 := by
  have h1 := one_le_jbr ξ
  have h2 : jbr ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

theorem continuous_jbr : Continuous jbr := by unfold jbr; fun_prop

theorem integrable_div_jbr (g : 𝓢(E3, ℂ)) : Integrable (fun ξ => ‖g ξ‖ ^ 2 / jbr ξ) := by
  refine (integrable_norm_sq g).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact ((g.continuous.norm.pow 2).div continuous_jbr
      fun ξ => (one_pos.trans_le (one_le_jbr ξ)).ne').aestronglyMeasurable
  · have h1 := one_le_jbr ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) h1

theorem integrable_norm_sq_mul_sq (g : 𝓢(E3, ℂ)) :
    Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2) := by
  refine ((integrable_pow_mul volume g 2).mul_const (SchwartzMap.seminorm ℝ 0 0 g)).mono' ?_
    (Filter.Eventually.of_forall fun ξ => ?_)
  · exact ((continuous_norm.pow 2).mul (g.continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq (‖g ξ‖), ← mul_assoc]
    gcongr
    exact g.norm_le_seminorm ℝ ξ

theorem integrable_jbr_mul (g : 𝓢(E3, ℂ)) : Integrable (fun ξ => jbr ξ * ‖g ξ‖ ^ 2) := by
  refine ((integrable_norm_sq g).add (integrable_norm_sq_mul_sq g)).mono' ?_
    (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (continuous_jbr.mul (g.continuous.norm.pow 2)).aestronglyMeasurable
  · have h1 := one_le_jbr ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [jbr_le ξ, sq_nonneg ‖g ξ‖]

/-- **Pairing of `H^{-1/2}` with `H^{1/2} ⊂ H¹`.** For Schwartz `f, φ` on `ℝ³`,
`|∫ φ̄ f|² ≤ (∫ |𝓕 f|² / ⟨ξ⟩) (‖φ‖²_{L²} + ‖∇φ‖²_{L²})`. -/
theorem norm_integral_conj_mul_sq_le (f φ : 𝓢(E3, ℂ)) :
    ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤
      (∫ ξ, ‖𝓕 f ξ‖ ^ 2 / jbr ξ) * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
  set A := ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / jbr ξ
  set B := ∫ ξ, jbr ξ * ‖𝓕 φ ξ‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun ξ => by
    have := one_le_jbr ξ; positivity
  have hB0 : 0 ≤ B := integral_nonneg fun ξ => by
    have := one_le_jbr ξ; positivity
  have hP : ∫ x, conj (φ x) * f x = ∫ ξ, conj (𝓕 φ ξ) * 𝓕 f ξ := by
    have := integral_inner_fourier_fourier φ f
    simp only [RCLike.inner_apply'] at this
    exact this.symm
  set X := ∫ ξ, ‖𝓕 φ ξ‖ * ‖𝓕 f ξ‖
  have hX : ‖∫ x, conj (φ x) * f x‖ ≤ X := by
    rw [hP]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [X]
  have hX0 : 0 ≤ X := integral_nonneg fun ξ => by positivity
  have hAM : ∀ t : ℝ, 0 < t → X ≤ (t * A + B / t) / 2 := by
    intro t ht
    have hpt : ∀ ξ, ‖𝓕 φ ξ‖ * ‖𝓕 f ξ‖ ≤
        (t * (‖𝓕 f ξ‖ ^ 2 / jbr ξ) + jbr ξ * ‖𝓕 φ ξ‖ ^ 2 / t) / 2 := by
      intro ξ
      have hw : 0 < jbr ξ := one_pos.trans_le (one_le_jbr ξ)
      have key : t * (‖𝓕 f ξ‖ ^ 2 / jbr ξ) + jbr ξ * ‖𝓕 φ ξ‖ ^ 2 / t -
          2 * (‖𝓕 φ ξ‖ * ‖𝓕 f ξ‖) =
          (t * ‖𝓕 f ξ‖ - jbr ξ * ‖𝓕 φ ξ‖) ^ 2 / (t * jbr ξ) := by
        field_simp; ring
      have : 0 ≤ (t * ‖𝓕 f ξ‖ - jbr ξ * ‖𝓕 φ ξ‖) ^ 2 / (t * jbr ξ) := by positivity
      linarith
    have hi : Integrable (fun ξ =>
        (t * (‖𝓕 f ξ‖ ^ 2 / jbr ξ) + jbr ξ * ‖𝓕 φ ξ‖ ^ 2 / t) / 2) :=
      ((((integrable_div_jbr (𝓕 f)).const_mul t).add
        ((integrable_jbr_mul (𝓕 φ)).div_const t)).div_const 2)
    calc X ≤ ∫ ξ, (t * (‖𝓕 f ξ‖ ^ 2 / jbr ξ) + jbr ξ * ‖𝓕 φ ξ‖ ^ 2 / t) / 2 :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity) hi
            (Filter.Eventually.of_forall hpt)
      _ = (t * A + B / t) / 2 := by
          rw [integral_div, integral_add ((integrable_div_jbr (𝓕 f)).const_mul t)
            ((integrable_jbr_mul (𝓕 φ)).div_const t), integral_const_mul, integral_div]
  have hXAB := sq_le_mul_of_forall_le hX0 hA hB0 hAM
  have hBle : B ≤ (∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
    have h1 : B ≤ ∫ ξ, (‖𝓕 φ ξ‖ ^ 2 + ‖ξ‖ ^ 2 * ‖𝓕 φ ξ‖ ^ 2) :=
      integral_mono (integrable_jbr_mul _)
        ((integrable_norm_sq _).add (integrable_norm_sq_mul_sq _)) fun ξ => by
          have := jbr_le ξ
          nlinarith [sq_nonneg ‖𝓕 φ ξ‖]
    rw [integral_add (integrable_norm_sq _) (integrable_norm_sq_mul_sq _),
      integral_norm_sq_fourier] at h1
    have h2 := integral_norm_sq_mul_fourier_le φ
    have h3 : 0 ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := integral_nonneg fun x => by positivity
    have h4 : 3 / (4 * π ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    nlinarith
  calc ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤ X ^ 2 := by gcongr
    _ ≤ A * B := hXAB
    _ ≤ _ := by gcongr

/-- **Frozen coercivity in the norm dual to `H¹`.** BR-11f's cut-off `ψ` gives, for every bending
`α` and frame `A`, `c |∫ φ̄ f|² ≤ (‖φ‖²_{L²} + ‖Dφ‖²_{L²}) Re ⟨f, N f⟩` for Schwartz `f, φ`:
the shape of `LensCapCoercivity` with `k = 0`, for the frozen operator only and in scaled
variables (rescaling to a cap costs powers of `h`). -/
theorem exists_launch_cutoff_coercive {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (f φ : 𝓢(E3, ℂ)),
        gaussConst α₀ / 2 / √(1 + frobSq A) * ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤
          ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
            (∫ z, conj (f z) * launchOp α ψ A f z).re := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_elliptic hα₀ h01
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hS₀ S hS
  refine ⟨ψ, h1, h2, h3, h4, fun α hα A f φ => ?_⟩
  have he := h5 α hα A f
  have hpair := norm_integral_conj_mul_sq_le f φ
  have hc : 0 ≤ gaussConst α₀ / 2 / √(1 + frobSq A) :=
    div_nonneg (half_pos (gaussConst_pos hα₀)).le (Real.sqrt_nonneg _)
  have hH : 0 ≤ (∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2 :=
    add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)
  have hj : (∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2)) = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / jbr ξ := by
    simp only [jbr, fourier_coe]
  rw [hj] at he
  calc gaussConst α₀ / 2 / √(1 + frobSq A) * ‖∫ x, conj (φ x) * f x‖ ^ 2
      ≤ gaussConst α₀ / 2 / √(1 + frobSq A) *
          ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 / jbr ξ) * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hpair hc
    _ = (gaussConst α₀ / 2 / √(1 + frobSq A) * ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / jbr ξ) *
          ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by ring
    _ ≤ _ := by rw [mul_comm _ ((∫ x, ‖φ x‖ ^ 2) + _)]; exact mul_le_mul_of_nonneg_left he hH

end MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
