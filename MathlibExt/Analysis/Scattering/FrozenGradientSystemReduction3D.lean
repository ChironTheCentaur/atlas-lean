/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# The flat gradient system of the Stefanov–Uhlmann identity reduces to the X-ray transform

For two conformal metrics `g₂ = e^{2f} g₁` with the same lens data, the Stefanov–Uhlmann identity
gives, on every ray `γ`, the equation `∫ A_γ(s) ∇f(γ(s)) ds = 0` in `ℝ⁶`. It is linear in `∇f`
once the weight is fixed (the weight itself depends on `f` through the flow of `g₂`), with
weight `A_γ(s) = ∂_vΦ₂(γ(s), γ'(s); t_γ − s) ∘ P_{γ'(s)}` and `P_v w = ‖v‖² w − 2 ⟪w, v⟫ v`.
Its velocity block is `∫ (P + E') ∇f`. This file treats the FROZEN FLAT MODEL of that block:
straight lines in `ℝ³`, the exact weight `P_d` (no error `E'`), and Schwartz `f`.

* `fourier_eq_zero_of_lineIntegral_eq_zero` (Fourier slice step): if every line integral of an
  integrable `g` in direction `d ≠ 0` vanishes, then `𝓕 g` vanishes on `d^⊥`. Proved by a shear
  `(x, s) ↦ (x + s d, s)` and a Gaussian in the `d` coordinate; no slice theorem is assumed.
* `integral_fderiv_line_eq_zero`: `∫ ∂_d f(z + s d) ds = 0` for Schwartz `f`, `d ≠ 0`.
* `eq_zero_of_vBlock_lineIntegral_eq_zero` (headline): if `∫ ⟪P_d ∇f(z + s d), e⟫ ds = 0` for
  every line `z + ℝ d` and every `e`, then `f = 0`. The `d`-term integrates to zero, so the data
  are `‖d‖² ∫ ∂_e f`, i.e. the X-ray transform of `∂_e f`; the slice step and
  `𝓕(∂_ξ f)(ξ) = 2πi ‖ξ‖² 𝓕 f(ξ)` then give `𝓕 f = 0` off `0`, hence everywhere.

## Scope (read before using)

* FROZEN AND FLAT: straight lines, all of them (every point and every direction), Euclidean
  metric, model weight with `E = E' = 0`. There is no collar, no curved metric, no local data and
  no weight error. It is rung S2 of `herglotz-d1/br12c2-step2/OPEN_CHECK.md` in the project files.
* It does NOT prove the named per-pair injectivity hypothesis of BR-12c-2 for any metric. The
  curved version needs the weight to be `C¹` across rays (moving `∇_⊥` from `f` onto the weight),
  the box comparison and the inner-edge weight: rungs S3-S9 there.
* SCHWARTZ ONLY: `f : 𝓢(ℝ³, ℂ)`. The class the per-pair hypothesis uses (`C¹` with compact
  support) is NOT covered; compactly supported smooth `f` are (they are Schwartz).
* Only the velocity block is used; the position block `∫ (t − s) P ∇f` is not needed here.

## References

No mathematical novelty is claimed: this is the Fourier slice theorem.

* F. Natterer, *The Mathematics of Computerized Tomography*, Wiley/Teubner 1986, Thm II.1.1
  (projection-slice theorem); S. Helgason, *The Radon Transform*, 2nd ed., Birkhäuser 1999.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332 (the conformal case and the weighted gradient transform).
* P. Stefanov, G. Uhlmann, *Rigidity for metrics with the same lengths of geodesics*,
  Math. Res. Lett. 5 (1998) (the identity).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D

open MeasureTheory Real
open scoped FourierTransform InnerProductSpace SchwartzMap LineDeriv

local notation "E3" => EuclideanSpace ℝ (Fin 3)


/-- The shear `(x, s) ↦ (x + s • d, s)` preserves Lebesgue measure on `E3 × ℝ`. -/
theorem measurePreserving_shear (d : E3) :
    MeasurePreserving (fun p : E3 × ℝ => (p.1 + p.2 • d, p.2)) := by
  have h2 : MeasurePreserving (fun q : ℝ × E3 => (q.1, q.2 + q.1 • d))
      ((volume : Measure ℝ).prod (volume : Measure E3)) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun s x => x + s • d) (by fun_prop)
      (Filter.Eventually.of_forall fun s => map_add_right_eq_self volume (s • d))
  have := (Measure.measurePreserving_swap.comp h2).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure E3)) (ν := (volume : Measure ℝ)))
  exact this

/-- The shear as a measurable equivalence. -/
def shearEquiv (d : E3) : E3 × ℝ ≃ᵐ E3 × ℝ where
  toFun p := (p.1 + p.2 • d, p.2)
  invFun p := (p.1 - p.2 • d, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable fun p : E3 × ℝ => (p.1 + p.2 • d, p.2); fun_prop
  measurable_invFun := by
    change Measurable fun p : E3 × ℝ => (p.1 - p.2 • d, p.2); fun_prop

/-- The Gaussian section integral: `∫ exp (-(a - s c)²) ds = |c⁻¹| √π`. -/
theorem integral_gauss_shift (a c : ℝ) :
    ∫ s : ℝ, Real.exp (-(a - s * c) ^ 2) = |c⁻¹| * √π := by
  have h1 := Measure.integral_comp_mul_right (fun u : ℝ => Real.exp (-(a - u) ^ 2)) c
  rw [h1, integral_sub_left_eq_self (fun u : ℝ => Real.exp (-u ^ 2)) volume a, smul_eq_mul]
  have := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at this
  rw [this]


/-- The Gaussian used to localise in the `d` coordinate. -/
def sliceGauss (u : ℝ) : ℝ := Real.exp (-u ^ 2)

theorem integrable_sliceGauss_shift (a : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun s : ℝ => sliceGauss (a - s * c)) := by
  have h1 : Integrable (fun u : ℝ => sliceGauss (a - u)) := by
    have := (integrable_exp_neg_mul_sq one_pos).comp_sub_left a
    simpa [sliceGauss] using this
  exact h1.comp_mul_right' hc

theorem integral_sliceGauss_shift (a c : ℝ) :
    ∫ s : ℝ, sliceGauss (a - s * c) = |c⁻¹| * √π := integral_gauss_shift a c

/-- The phase-weighted function `y ↦ e(-⟪y, ξ⟫) g y`. -/
def phased (g : E3 → ℂ) (ξ : E3) (y : E3) : ℂ := 𝐞 (-⟪y, ξ⟫_ℝ) • g y

/-- The integrand after the shear. -/
def shearInt (g : E3 → ℂ) (d ξ : E3) (c : ℝ) (p : E3 × ℝ) : ℂ :=
  (sliceGauss (⟪p.1, d⟫_ℝ - p.2 * c) : ℂ) * phased g ξ p.1

theorem integrable_phased {g : E3 → ℂ} (hg : Integrable g) (ξ : E3) :
    Integrable (phased g ξ) := by
  refine (integrable_norm_iff ?_).1 ?_
  · exact (Real.continuous_fourierChar.comp
      (by fun_prop : Continuous fun y : E3 => -⟪y, ξ⟫_ℝ)).aestronglyMeasurable.smul hg.1
  · simpa [phased, Circle.norm_smul] using hg.norm

theorem integrable_shearInt {g : E3 → ℂ} (hg : Integrable g) (d ξ : E3) {c : ℝ} (hc : c ≠ 0) :
    Integrable (shearInt g d ξ c) (volume.prod volume) := by
  have hG := integrable_phased hg ξ
  rw [integrable_prod_iff]
  · refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · exact ((integrable_sliceGauss_shift ⟪y, d⟫_ℝ hc).ofReal).mul_const (phased g ξ y)
    · have : (fun y => ∫ s, ‖shearInt g d ξ c (y, s)‖) =
          fun y => (|c⁻¹| * √π) * ‖phased g ξ y‖ := by
        funext y
        simp only [shearInt, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [integral_mul_const]
        congr 1
        simp_rw [sliceGauss, abs_of_pos (Real.exp_pos _)]
        exact integral_gauss_shift _ _
      rw [this]; exact hG.norm.const_mul _
  · refine AEStronglyMeasurable.mul ?_ hG.aestronglyMeasurable.comp_fst
    refine Continuous.aestronglyMeasurable ?_
    unfold sliceGauss
    fun_prop

/-- **Fourier slice step.** If every line integral of `g` in direction `d ≠ 0` vanishes, then
`𝓕 g` vanishes on the plane `d^⊥`. -/
theorem fourier_eq_zero_of_lineIntegral_eq_zero {g : E3 → ℂ} (hg : Integrable g) {d ξ : E3}
    (hd : d ≠ 0) (hdξ : ⟪d, ξ⟫_ℝ = 0) (hX : ∀ z : E3, ∫ s : ℝ, g (z + s • d) = 0) :
    𝓕 g ξ = 0 := by
  have hc0 : 0 < ‖d‖ ^ 2 := by positivity
  have hFp := integrable_shearInt hg d ξ hc0.ne'
  have hT := measurePreserving_shear d
  have hF : Integrable (shearInt g d ξ (‖d‖ ^ 2)) := hFp
  have hFT : Integrable (shearInt g d ξ (‖d‖ ^ 2) ∘ fun p : E3 × ℝ => (p.1 + p.2 • d, p.2)) :=
    (hT.integrable_comp hF.aestronglyMeasurable).2 hF
  have hFTp : Integrable (shearInt g d ξ (‖d‖ ^ 2) ∘ fun p : E3 × ℝ => (p.1 + p.2 • d, p.2))
    (volume.prod volume) := hFT
  have e1 : ∀ x : E3, ∀ s : ℝ, ⟪x + s • d, d⟫_ℝ - s * ‖d‖ ^ 2 = ⟪x, d⟫_ℝ := by
    intro x s; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have e2 : ∀ x : E3, ∀ s : ℝ, ⟪x + s • d, ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
    intro x s; rw [inner_add_left, real_inner_smul_left, hdξ]; ring
  have hcomp : ∀ x : E3, ∀ s : ℝ,
      (shearInt g d ξ (‖d‖ ^ 2) ∘ fun p : E3 × ℝ => (p.1 + p.2 • d, p.2)) (x, s) =
      ((sliceGauss ⟪x, d⟫_ℝ : ℝ) : ℂ) * (𝐞 (-⟪x, ξ⟫_ℝ) • g (x + s • d)) := by
    intro x s
    simp only [Function.comp, shearInt, phased]
    rw [e1, e2]
  have h1 : ∫ p, (shearInt g d ξ (‖d‖ ^ 2) ∘ fun p : E3 × ℝ => (p.1 + p.2 • d, p.2)) p
      ∂(volume.prod volume) = 0 := by
    rw [integral_prod _ hFTp]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    change ∫ s, (shearInt g d ξ (‖d‖ ^ 2) ∘ fun p : E3 × ℝ => (p.1 + p.2 • d, p.2)) (x, s) = 0
    simp_rw [hcomp x, Circle.smul_def, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, hX, mul_zero, mul_zero]
  have h2 : ∫ p, shearInt g d ξ (‖d‖ ^ 2) p ∂(volume.prod volume) =
      ((|(‖d‖ ^ 2)⁻¹| * √π : ℝ) : ℂ) * 𝓕 g ξ := by
    rw [integral_prod _ hFp, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change ∫ s, shearInt g d ξ (‖d‖ ^ 2) (y, s) = _
    simp only [shearInt, phased]
    rw [integral_mul_const, integral_complex_ofReal, integral_sliceGauss_shift]
  have h3 : ∫ p, (shearInt g d ξ (‖d‖ ^ 2) ∘ fun p : E3 × ℝ => (p.1 + p.2 • d, p.2)) p
      ∂(volume.prod volume) = ∫ p, shearInt g d ξ (‖d‖ ^ 2) p ∂(volume.prod volume) :=
    (measurePreserving_shear d).integral_comp (shearEquiv d).measurableEmbedding _
  have hk : ((|(‖d‖ ^ 2)⁻¹| * √π : ℝ) : ℂ) ≠ 0 := by
    have : 0 < |(‖d‖ ^ 2)⁻¹| * √π := by positivity
    exact_mod_cast this.ne'
  have h4 : ((|(‖d‖ ^ 2)⁻¹| * √π : ℝ) : ℂ) * 𝓕 g ξ = 0 := by rw [← h2, ← h3, h1]
  exact (mul_eq_zero.1 h4).resolve_left hk

/-- The line `s ↦ z + s • d` has temperate growth. -/
theorem hasTemperateGrowth_line (z d : E3) :
    (fun s : ℝ => z + s • d).HasTemperateGrowth := by
  have h := (Function.HasTemperateGrowth.const z).add
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).hasTemperateGrowth)
  convert h using 1
  funext s; simp

theorem line_upper (z : E3) {d : E3} (hd : d ≠ 0) :
    ∃ (k : ℕ) (C : ℝ), ∀ s : ℝ, ‖s‖ ≤ C * (1 + ‖z + s • d‖) ^ k := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  refine ⟨1, (1 + ‖z‖) / ‖d‖, fun s => ?_⟩
  rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ hd']
  have h1 : ‖s‖ * ‖d‖ ≤ ‖z + s • d‖ + ‖z‖ := by
    rw [← norm_smul]
    calc ‖s • d‖ = ‖(z + s • d) - z‖ := by simp
      _ ≤ ‖z + s • d‖ + ‖z‖ := norm_sub_le _ _
  nlinarith [norm_nonneg z, norm_nonneg (z + s • d)]

/-- A Schwartz function restricted to a line is a Schwartz function of the line parameter. -/
def lineRestrict (z : E3) {d : E3} (hd : d ≠ 0) : 𝓢(E3, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℝ (hasTemperateGrowth_line z d) (line_upper z hd)

theorem lineRestrict_apply (z : E3) {d : E3} (hd : d ≠ 0) (f : 𝓢(E3, ℂ)) (s : ℝ) :
    lineRestrict z hd f s = f (z + s • d) := rfl

theorem integrable_line (f : 𝓢(E3, ℂ)) (z : E3) {d : E3} (hd : d ≠ 0) :
    Integrable (fun s : ℝ => f (z + s • d)) :=
  (lineRestrict z hd f).integrable

/-- The derivative along the line integrates to zero. -/
theorem integral_fderiv_line_eq_zero (f : 𝓢(E3, ℂ)) (z : E3) {d : E3} (hd : d ≠ 0) :
    ∫ s : ℝ, fderiv ℝ f (z + s • d) d = 0 := by
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s : ℝ => f (z + s • d))
    (fun s => ?_) ?_ (integrable_line f z hd)
  · have h1 : HasDerivAt (fun s : ℝ => z + s • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add z
    exact (f.differentiableAt.hasFDerivAt).comp_hasDerivAt s h1
  · exact integrable_line (∂_{d} f) z hd


/-- Every vector of `ℝ³` has a nonzero orthogonal vector. -/
theorem exists_ne_zero_inner_eq_zero (ξ : E3) : ∃ d : E3, d ≠ 0 ∧ ⟪d, ξ⟫_ℝ = 0 := by
  by_cases hξ : ξ = 0
  · refine ⟨EuclideanSpace.single 0 1, ?_, by simp [hξ]⟩
    intro h; have := congrArg (fun v : E3 => v 0) h; simp at this
  · have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    have h2 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hξ
    have hpos : 0 < Module.finrank ℝ (ℝ ∙ ξ)ᗮ := by omega
    obtain ⟨⟨d, hdm⟩, hd0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
    refine ⟨d, fun h => hd0 (by simp [h]), ?_⟩
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hdm
    rwa [real_inner_comm] at this

/-- The model velocity block of the Stefanov–Uhlmann weight paired with `e`:
`⟪P_d ∇f, e⟫ = ‖d‖² ∂_e f − 2 ⟪e, d⟫ ∂_d f`, where `P_d w = ‖d‖² w − 2 ⟪w, d⟫ d`. -/
def vBlock (f : 𝓢(E3, ℂ)) (d e : E3) (x : E3) : ℂ :=
  (‖d‖ ^ 2 : ℂ) * fderiv ℝ f x e - 2 * (⟪e, d⟫_ℝ : ℂ) * fderiv ℝ f x d

/-- **Frozen injectivity of the gradient system (S2).** If the model velocity block
`∫ P_d ∇f(z + s d) ds` vanishes on every straight line, then `f = 0`. -/
theorem eq_zero_of_vBlock_lineIntegral_eq_zero (f : 𝓢(E3, ℂ))
    (h : ∀ z d e : E3, ∫ s : ℝ, vBlock f d e (z + s • d) = 0) : f = 0 := by
  have hF : ∀ ξ : E3, ξ ≠ 0 → 𝓕 (f : E3 → ℂ) ξ = 0 := by
    intro ξ hξ
    obtain ⟨d, hd, hdξ⟩ := exists_ne_zero_inner_eq_zero ξ
    have hd2 : (‖d‖ ^ 2 : ℂ) ≠ 0 := by
      have : 0 < ‖d‖ := norm_pos_iff.2 hd
      exact_mod_cast (by positivity : (0 : ℝ) < ‖d‖ ^ 2).ne'
    -- the line integrals of `∂_ξ f` vanish
    have hX : ∀ z : E3, ∫ s : ℝ, (∂_{ξ} f : 𝓢(E3, ℂ)) (z + s • d) = 0 := by
      intro z
      have hz := h z d ξ
      have i1 := (integrable_line (∂_{ξ} f : 𝓢(E3, ℂ)) z hd).const_mul (‖d‖ ^ 2 : ℂ)
      have i2 := (integrable_line (∂_{d} f : 𝓢(E3, ℂ)) z hd).const_mul (2 * (⟪ξ, d⟫_ℝ : ℂ))
      unfold vBlock at hz
      simp only [← SchwartzMap.lineDerivOp_apply_eq_fderiv] at hz
      rw [integral_sub i1 i2, integral_const_mul, integral_const_mul] at hz
      have h0 : ∫ s : ℝ, (∂_{d} f : 𝓢(E3, ℂ)) (z + s • d) = 0 := integral_fderiv_line_eq_zero f z hd
      rw [h0, mul_zero, sub_zero] at hz
      exact (mul_eq_zero.1 hz).resolve_left hd2
    have h1 := fourier_eq_zero_of_lineIntegral_eq_zero (∂_{ξ} f : 𝓢(E3, ℂ)).integrable hd hdξ hX
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq] at h1
    have hg : (fun x : E3 => ⟪x, ξ⟫_ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip ξ).hasTemperateGrowth
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg] at h1
    have hξξ : ⟪ξ, ξ⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    rw [smul_eq_zero] at h1
    have hpi : (2 * π * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    rcases h1 with h1 | h1
    · exact absurd h1 hpi
    · rw [smul_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 hξξ
      · rwa [SchwartzMap.fourier_coe] at h1
  have hall : 𝓕 (f : E3 → ℂ) = 0 := by
    have hc : Continuous (𝓕 (f : E3 → ℂ)) := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous
    refine Continuous.ext_on (dense_compl_singleton (0 : E3)) hc continuous_const ?_
    intro ξ hξ; exact hF ξ hξ
  have hS : 𝓕 f = 0 := by
    ext ξ; rw [← SchwartzMap.fourier_coe] at hall; simpa using congrFun hall ξ
  have := congrArg 𝓕⁻ hS
  rw [FourierTransform.fourierInv_fourier_eq] at this
  rw [this]; ext x; simp

end MathlibExt.Analysis.Scattering.FrozenGradientSystemReduction3D
