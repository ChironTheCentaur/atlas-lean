/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
public import MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D

/-!
# Operator-norm stability of the frozen launch operator (BR-12d)

`launchOp` is the frozen conjugated normal operator of `BasePointCutoffFrozenEllipticity3D`. Its
quadratic form is `∫ σ |𝓕 f|²` with `Re σ(ξ) ≥ c/√(1 + ‖ξ‖²)`. This file turns that lower bound
into a bound that is linear in `‖N f‖`:

* `fourier_genOp`, `fourier_launchOp`: the Fourier multiplier identity
  `𝓕 (N f) ξ = σ(ξ) 𝓕 f ξ` for Schwartz `f`. The repository had only the quadratic form.
* `integrable_launchOp`: `N f` is integrable, so `𝓕` is additive on `N f + r`.
* `launchOp_stability` (headline 1): with `w = 1 + ‖ξ‖²` and `c₀ = stabConst α₀ A`,
  `∫ ‖𝓕 f‖²/w^{1/2} ≤ c₀⁻² ∫ w^{1/2} ‖𝓕 (N f)‖²`, i.e.
  `‖f‖_{H^{-1/2}} ≤ c₀⁻¹ ‖N f‖_{H^{1/2}}` in the Fourier norms `‖u‖²_{H^s} = ∫ w^s ‖𝓕 u‖²`
  (Mathlib's 2π convention; equivalent to the usual norms up to constants).
* `launchOp_add_stability` (headline 2, perturbation): if `r` is integrable and
  `‖r‖²_{H^{1/2}} ≤ (c₀/2)² ‖f‖²_{H^{-1/2}}`, then `‖f‖_{H^{-1/2}} ≤ (2/c₀) ‖N f + r‖_{H^{1/2}}`.
  With `r = R f` this is the stability of `N + R`.
* `launchOp_sup_interp` (headline 3): with #1551, for `k > 2` and `θ = (k−2)/(k+1/2)`,
  `‖f x‖ ≤ π (c₀⁻² ‖N f‖²_{H^{1/2}})^{θ/2} ‖f‖_{H^k}^{1−θ}`. For `k = 5`, `θ = 6/11 > 1/2`
  (`launchOp_sup_interp_five`).
* `exists_launch_cutoff_stability`: one `C_c^∞` cut-off serves all bendings and frames; the
  constant `c₀` still depends on the frame, like `(1 + ‖A‖²)^{-1/2}`.

## Scope

* FROZEN and FLAT. `launchOp` acts on Schwartz functions on all of `ℝ³`, with a constant frame `A`
  and bending `α(θ)`. There is no cap and no curved metric. Nothing here is about a lens cap.
* It does not use `LensCapCoercivity`, and it does not prove it. To use these bounds on a cap one
  still needs (1) the comparison of the curved operator with the frozen one, and (2) a bound of
  `‖N f‖_{H^{1/2}}` by the data. The data of `QuantitativeCarlemanCapStability3D` are sup bounds on
  chord integrals, and those control no half derivative. Neither step is done here.
* Headline 2 is a conditional. Its hypothesis on `r = R f` is an `H^{-1/2} → H^{1/2}` bound
  with `R f` integrable. No remainder bound proved so far has that form: the `L² → H¹` bounds and
  the form-level `H^{-1/2}` bounds of the BR-11b pieces do not give it.
* The `H^k` factor is the Fourier norm `∫ (1 + ‖ξ‖²)^k ‖𝓕 f‖²`; bounding it by a `C^k` norm
  is not done.
* The square root of `QuantitativeCarlemanCapStability3D` comes from bounding a form. Here the
  bound is linear in `‖N f‖`, but only for this frozen model.

## References

No mathematical novelty is claimed: this is Plancherel and the elliptic lower bound.

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. 205 (2016), 83–120 (arXiv:1210.2084), Section 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D

open MeasureTheory Real Set Filter Topology
open scoped FourierTransform SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.SobolevH2ToSupNormInterp3D

/-! ## The Fourier multiplier identity for a weighted line family -/

section Generic

variable {W : ℝ × ℝ × ℝ → ℝ} {D : ℝ → ℝ → E3}

/-- `(z, p) ↦ W p · f (z + t D)` is integrable on `ℝ³ × parameters`. -/
theorem integrable_genKernel (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) :
    Integrable (fun q : E3 × (ℝ × ℝ × ℝ) => (W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1))
      (volume.prod paramMeasure) := by
  have hshift : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => q.1 + q.2.2.2 • D q.2.1 q.2.2.1 := by
    have hd : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => D q.2.1 q.2.2.1 :=
      hDc.comp (by fun_prop : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => (q.2.1, q.2.2.1))
    fun_prop
  have hc : Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
      (W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1) :=
    (Complex.continuous_ofReal.comp (hWc.comp continuous_snd)).mul (f.continuous.comp hshift)
  refine (integrable_prod_iff' hc.aestronglyMeasurable).2 ⟨Eventually.of_forall fun p => ?_, ?_⟩
  · exact ((f.integrable (μ := volume)).comp_add_right (p.2.2 • D p.1 p.2.1)).const_mul (W p : ℂ)
  · refine (hWi.mul_const (∫ z, ‖f z‖)).congr (Eventually.of_forall fun p => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0 p)]
    rw [integral_const_mul,
      integral_add_right_eq_self (μ := volume) (fun z => ‖f z‖) (p.2.2 • D p.1 p.2.1)]

/-- `N f` is integrable. -/
theorem integrable_genOp (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) : Integrable (genOp W D f) :=
  (integrable_genKernel hW0 hWc hWi hDc f).integral_prod_left

/-- The translation rule for `𝓕`, in the phase of `genPhase`. -/
theorem fourier_shift (f : E3 → ℂ) (w ξ : E3) :
    ∫ z, Real.fourierChar (-inner ℝ z ξ) • f (z + w) =
      Complex.exp (2 * π * Complex.I * inner ℝ w ξ) * 𝓕 f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ E3) f w) ξ
  change 𝓕 (f ∘ fun v => v + w) ξ = _ at h
  rw [Real.fourier_eq] at h
  simp only [Function.comp_apply] at h
  rw [h, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  simp only [innerₗ_apply_apply]
  congr 2; push_cast; ring

/-- **Fourier multiplier identity:** `𝓕 (N f) ξ = σ(ξ) 𝓕 f ξ` for Schwartz `f`. -/
theorem fourier_genOp (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) (ξ : E3) :
    𝓕 (genOp W D f) ξ = genSymbol W D ξ * 𝓕 (f : E3 → ℂ) ξ := by
  have hK := integrable_genKernel hW0 hWc hWi hDc f
  have hK' : Integrable (fun q : E3 × (ℝ × ℝ × ℝ) => (Real.fourierChar (-inner ℝ q.1 ξ) : ℂ) *
      ((W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1))) (volume.prod paramMeasure) := by
    refine hK.norm.mono' ?_ (Eventually.of_forall fun q => ?_)
    · refine AEStronglyMeasurable.mul ?_ hK.aestronglyMeasurable
      have hi : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => -inner ℝ q.1 ξ :=
        ((continuous_fst (X := E3) (Y := ℝ × ℝ × ℝ)).inner continuous_const).neg
      exact (continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp hi)).aestronglyMeasurable
    · rw [norm_mul, Circle.norm_coe, one_mul]
  rw [Real.fourier_eq]
  unfold genOp
  simp_rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap hK']
  unfold genSymbol
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have e1 : ∀ z, (Real.fourierChar (-inner ℝ z ξ) : ℂ) * ((W p : ℂ) * f (z + p.2.2 • D p.1 p.2.1))
      = (W p : ℂ) * (Real.fourierChar (-inner ℝ z ξ) • f (z + p.2.2 • D p.1 p.2.1)) := by
    intro z; rw [Circle.smul_def, smul_eq_mul]; ring
  simp_rw [e1, integral_const_mul, fourier_shift]
  simp only [genPhase, real_inner_smul_left]
  push_cast; ring

/-- `‖σ(ξ)‖ ≤ ∫ W`. -/
theorem norm_genSymbol_le (hW0 : ∀ p, 0 ≤ W p) (ξ : E3) :
    ‖genSymbol W D ξ‖ ≤ ∫ p, W p ∂paramMeasure := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext p
  rw [norm_mul, norm_genPhase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hW0 p)]

end Generic

/-! ## The launch operator -/

/-- `𝓕 (launchOp f) ξ = bpSymbol ξ · 𝓕 f ξ`. -/
theorem fourier_launchOp {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) (ξ : E3) :
    𝓕 (launchOp α ψ A f) ξ = bpSymbol α ψ A ξ * 𝓕 (f : E3 → ℂ) ξ := by
  have hc := h.smooth.continuous
  have h0 : ∀ p, 0 ≤ bpWeight α ψ p := fun p => mul_nonneg (Real.exp_pos _).le (h.nonneg _)
  have he : launchOp α ψ A f = genOp (bpWeight α ψ) (anisoDir A) f :=
    funext fun z => launchOp_eq_genOp hα hc A f.continuous z
  rw [he]
  exact fourier_genOp h0 (hα.continuous_bpWeight hc) (hα.integrable_bpWeight hc h.nonneg h.le_one)
    (continuous_anisoDir A) f ξ

theorem integrable_launchOp {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    Integrable (launchOp α ψ A f) := by
  have hc := h.smooth.continuous
  have h0 : ∀ p, 0 ≤ bpWeight α ψ p := fun p => mul_nonneg (Real.exp_pos _).le (h.nonneg _)
  have he : launchOp α ψ A f = genOp (bpWeight α ψ) (anisoDir A) f :=
    funext fun z => launchOp_eq_genOp hα hc A f.continuous z
  rw [he]
  exact integrable_genOp h0 (hα.continuous_bpWeight hc)
    (hα.integrable_bpWeight hc h.nonneg h.le_one) (continuous_anisoDir A) f

/-- The stability constant `c₀ = gaussConst α₀ / (2 √(1 + |A|²))`. -/
def stabConst (α₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  gaussConst α₀ / (2 * √(1 + frobSq A))

theorem stabConst_pos {α₀ : ℝ} (h : 0 < α₀) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < stabConst α₀ A := by
  have hF : 0 ≤ frobSq A := by unfold frobSq; positivity
  unfold stabConst; have := gaussConst_pos h; positivity

/-- **The symbol is elliptic of order `-1` in norm:** `c₀² ≤ (1 + ‖ξ‖²) ‖σ(ξ)‖²`. -/
theorem stabConst_sq_le {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    stabConst α₀ A ^ 2 ≤ jw ξ * ‖bpSymbol α ψ A ξ‖ ^ 2 := by
  have hF : 0 ≤ frobSq A := by unfold frobSq; positivity
  have hg := gaussConst_pos hα.pos
  have h1 := hα.bpSymbol_re_lower h hS hsmall A ξ
  have h2 : gaussConst α₀ / 2 / (√(1 + frobSq A) * √(jw ξ)) ≤
      gaussConst α₀ / 2 / √(freqSq A ξ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (freqSq_pos A ξ))
      (Real.sqrt_le_sqrt (freqSq_le A ξ))
  have h3 := (h2.trans h1).trans (Complex.re_le_norm _)
  have hj := jw_pos ξ
  have hsq : stabConst α₀ A = √(jw ξ) * (gaussConst α₀ / 2 / (√(1 + frobSq A) * √(jw ξ))) := by
    unfold stabConst
    have : 0 < √(jw ξ) := Real.sqrt_pos.2 hj
    field_simp
  have hnn : 0 ≤ gaussConst α₀ / 2 / (√(1 + frobSq A) * √(jw ξ)) := by positivity
  rw [hsq, mul_pow, Real.sq_sqrt hj.le]
  gcongr

/-! ## Headline 1: `‖f‖_{H^{-1/2}} ≤ c₀⁻¹ ‖N f‖_{H^{1/2}}` -/

/-- `(1 + ‖ξ‖²)^s ‖𝓕 (N f)‖²` is integrable for every `s`. -/
theorem integrable_jw_rpow_mul_fourier_launchOp {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ}
    (hα : BendBounds α₀ α₁ α) (h : SlopeCutoff S M ψ) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (f : 𝓢(E3, ℂ)) (s : ℝ) :
    Integrable fun ξ => jw ξ ^ s * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2 := by
  have hc := h.smooth.continuous
  have h0 : ∀ p, 0 ≤ bpWeight α ψ p := fun p => mul_nonneg (Real.exp_pos _).le (h.nonneg _)
  set K := ∫ p, bpWeight α ψ p ∂paramMeasure
  obtain ⟨g, hg⟩ : ∃ g : 𝓢(E3, ℂ), ⇑g = 𝓕 (f : E3 → ℂ) := ⟨𝓕 f, SchwartzMap.fourier_coe f⟩
  have hcF : Continuous (𝓕 (launchOp α ψ A f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (integrable_launchOp hα h A f)
  refine ((integrable_jw_rpow_mul_sq g s).const_mul (K ^ 2)).mono'
    ((continuous_jw.rpow_const fun ξ => Or.inl (jw_pos ξ).ne').mul
      (hcF.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have hj := Real.rpow_nonneg (jw_pos ξ).le s
  rw [Real.norm_of_nonneg (by positivity), fourier_launchOp hα h A f ξ, norm_mul, ← hg]
  have hb : ‖bpSymbol α ψ A ξ‖ ≤ K := norm_genSymbol_le h0 ξ
  have hb2 : ‖bpSymbol α ψ A ξ‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  calc jw ξ ^ s * (‖bpSymbol α ψ A ξ‖ * ‖g ξ‖) ^ 2
      = ‖bpSymbol α ψ A ξ‖ ^ 2 * (jw ξ ^ s * ‖g ξ‖ ^ 2) := by ring
    _ ≤ K ^ 2 * (jw ξ ^ s * ‖g ξ‖ ^ 2) := by gcongr

/-- The pointwise form: `‖F‖²/w^{1/2} ≤ c₀⁻² w^{1/2} ‖σ F‖²`. -/
theorem pointwise_stability {σ F : ℂ} {c₀ j : ℝ} (hc₀ : 0 < c₀) (hj : 0 < j)
    (hσ : c₀ ^ 2 ≤ j * ‖σ‖ ^ 2) :
    ‖F‖ ^ 2 / j ^ (1 / 2 : ℝ) ≤ c₀⁻¹ ^ 2 * (j ^ (1 / 2 : ℝ) * ‖σ * F‖ ^ 2) := by
  have hs : j ^ (1 / 2 : ℝ) = √j := (Real.sqrt_eq_rpow j).symm
  rw [hs, norm_mul]
  have hq : 0 < √j := Real.sqrt_pos.2 hj
  have hjj : √j * √j = j := Real.mul_self_sqrt hj.le
  rw [div_le_iff₀ hq]
  have key : c₀⁻¹ ^ 2 * (√j * (‖σ‖ * ‖F‖) ^ 2) * √j = c₀⁻¹ ^ 2 * (j * ‖σ‖ ^ 2) * ‖F‖ ^ 2 := by
    calc _ = c₀⁻¹ ^ 2 * ((√j * √j) * ‖σ‖ ^ 2) * ‖F‖ ^ 2 := by ring
      _ = _ := by rw [hjj]
  rw [key]
  have : 1 ≤ c₀⁻¹ ^ 2 * (j * ‖σ‖ ^ 2) := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]; exact hσ
  nlinarith [sq_nonneg ‖F‖]

/-- **Headline 1 (frozen operator-norm stability).** For every Schwartz `f`,
`∫ ‖𝓕 f‖²/(1+‖ξ‖²)^{1/2} ≤ c₀⁻² ∫ (1+‖ξ‖²)^{1/2} ‖𝓕 (N f)‖²`, i.e.
`‖f‖_{H^{-1/2}} ≤ c₀⁻¹ ‖N f‖_{H^{1/2}}`. -/
theorem launchOp_stability {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) :
    ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) ≤
      (stabConst α₀ A)⁻¹ ^ 2 * ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => ?_)
    ((integrable_jw_rpow_mul_fourier_launchOp hα h A f _).const_mul _)
    (Eventually.of_forall fun ξ => ?_)
  · exact div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
  · simp only
    rw [fourier_launchOp hα h A f ξ]
    exact pointwise_stability (stabConst_pos hα.pos A) (jw_pos ξ)
      (stabConst_sq_le hα h hS hsmall A ξ)

/-! ## Headline 2: perturbation -/

/-- `‖a‖² ≤ 2 ‖a + b‖² + 2 ‖b‖²`. -/
theorem norm_sq_le_two_add (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * ‖a + b‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le (a + b) (-b)
  rw [add_neg_cancel_right, norm_neg] at h
  have h' : ‖a‖ ^ 2 ≤ (‖a + b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a + b‖ - ‖b‖)]

/-- **Headline 2 (perturbation).** Let `r` be integrable with
`∫ w^{1/2} ‖𝓕 r‖² ≤ (c₀/2)² ∫ ‖𝓕 f‖²/w^{1/2}`. Then
`∫ ‖𝓕 f‖²/w^{1/2} ≤ (2/c₀)² ∫ w^{1/2} ‖𝓕 (N f + r)‖²`. With `r = R f` this is the stability of
`N + R` when `‖R f‖_{H^{1/2}} ≤ (c₀/2) ‖f‖_{H^{-1/2}}`. -/
theorem launchOp_add_stability {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) {r : E3 → ℂ} (hr : Integrable r)
    (hrI : Integrable fun ξ => jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 r ξ‖ ^ 2)
    (hR : ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 r ξ‖ ^ 2 ≤
      (stabConst α₀ A / 2) ^ 2 * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ)) :
    ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) ≤
      (2 / stabConst α₀ A) ^ 2 * ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f + r) ξ‖ ^ 2 := by
  have hc₀ := stabConst_pos hα.pos A
  have hN := integrable_launchOp hα h A f
  have hadd : 𝓕 (launchOp α ψ A f + r) = 𝓕 (launchOp α ψ A f) + 𝓕 r :=
    VectorFourier.fourierIntegral_add Real.continuous_fourierChar (by exact continuous_inner) hN hr
  have hcr : Continuous (𝓕 r) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hr
  have hcN : Continuous (𝓕 (launchOp α ψ A f)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hN
  have hIN := integrable_jw_rpow_mul_fourier_launchOp hα h A f (1 / 2)
  have hcw : Continuous fun ξ : E3 => jw ξ ^ (1 / 2 : ℝ) :=
    continuous_jw.rpow_const fun ξ => Or.inl (jw_pos ξ).ne'
  -- integrability of the perturbed integrand
  have hIS : Integrable fun ξ => jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f + r) ξ‖ ^ 2 := by
    rw [hadd]
    refine ((hIN.const_mul 2).add (hrI.const_mul 2)).mono'
      (hcw.mul ((hcN.add hcr).norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    have hj := Real.rpow_nonneg (jw_pos ξ).le (1 / 2 : ℝ)
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : ‖𝓕 (launchOp α ψ A f) ξ + 𝓕 r ξ‖ ^ 2 ≤
        2 * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2 + 2 * ‖𝓕 r ξ‖ ^ 2 := by
      have := norm_sq_le_two_add (𝓕 (launchOp α ψ A f) ξ + 𝓕 r ξ) (-𝓕 r ξ)
      rwa [add_neg_cancel_right, norm_neg] at this
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left h2 hj]
  -- `A ≤ 2 B + 2 C` with `A = ‖N f‖²`, `B = ‖N f + r‖²`, `C = ‖r‖²`
  have hABC : ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2 ≤
      2 * (∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f + r) ξ‖ ^ 2) +
        2 * ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 r ξ‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hIS.const_mul _)
      (hrI.const_mul _)]
    refine integral_mono hIN ((hIS.const_mul _).add (hrI.const_mul _)) fun ξ => ?_
    have hj := Real.rpow_nonneg (jw_pos ξ).le (1 / 2 : ℝ)
    have h2 := norm_sq_le_two_add (𝓕 (launchOp α ψ A f) ξ) (𝓕 r ξ)
    rw [hadd]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left h2 hj]
  have hst := launchOp_stability hα h hS hsmall A f
  set X := ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ)
  set Y := ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2
  set B := ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f + r) ξ‖ ^ 2
  set C := ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 r ξ‖ ^ 2
  set c := stabConst α₀ A
  -- `c² X ≤ Y ≤ 2 B + 2 C ≤ 2 B + c² X / 2`
  have h1 : c ^ 2 * X ≤ Y := by
    have := mul_le_mul_of_nonneg_left hst (sq_nonneg c)
    rwa [← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul] at this
  have h2 : c ^ 2 * X ≤ 4 * B := by nlinarith
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-! ## Headline 3: the sup norm, with #1551 -/

/-- **Headline 3.** For `k > 2` and `θ = (k−2)/(k+1/2)`,
`‖f x‖ ≤ π (c₀⁻² ‖N f‖²_{H^{1/2}})^{θ/2} ‖f‖_{H^k}^{1−θ}`. -/
theorem launchOp_sup_interp {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) {k : ℝ} (hk : 2 < k) (x : E3) :
    ‖f x‖ ≤ π * ((stabConst α₀ A)⁻¹ ^ 2 *
        ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2) ^ (interpExp (1 / 2) k / 2) *
      (∫ ξ, jw ξ ^ k * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2) ^ ((1 - interpExp (1 / 2) k) / 2) := by
  refine (norm_le_interp f (a := 1 / 2) (by norm_num) hk x).trans ?_
  have hθ := (interpExp_pos (a := 1 / 2) (by norm_num) hk).le
  have hIB : 0 ≤ ∫ ξ, jw ξ ^ k * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := integral_nonneg fun ξ =>
    mul_nonneg (Real.rpow_nonneg (jw_pos ξ).le _) (by positivity)
  have hIA : 0 ≤ ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) := integral_nonneg fun ξ =>
    div_nonneg (by positivity) (Real.rpow_nonneg (jw_pos ξ).le _)
  gcongr
  exact launchOp_stability hα h hS hsmall A f

/-- `θ = 6/11 > 1/2` for `k = 5`. -/
theorem interpExp_half_five : interpExp (1 / 2) 5 = 6 / 11 := by norm_num [interpExp]

/-- The `k = 5` instance: `‖f x‖ ≤ π (c₀⁻² ‖N f‖²_{H^{1/2}})^{3/11} ‖f‖²_{H^5}^{5/22}`, so the
exponent of `‖N f‖_{H^{1/2}}` is `θ = 6/11 > 1/2`. -/
theorem launchOp_sup_interp_five {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)) (x : E3) :
    ‖f x‖ ≤ π * ((stabConst α₀ A)⁻¹ ^ 2 *
        ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2) ^ (3 / 11 : ℝ) *
      (∫ ξ, jw ξ ^ (5 : ℝ) * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2) ^ (5 / 22 : ℝ) := by
  have h5 := launchOp_sup_interp hα h hS hsmall A f (k := 5) (by norm_num) x
  rw [interpExp_half_five] at h5
  convert h5 using 3 <;> norm_num

/-! ## One cut-off for all bendings and frames -/

/-- **Uniform form.** For all bendings with `α₀ ≤ α ≤ α₁` and all large radii `S` there is ONE
`C_c^∞` launch cut-off `ψ`, `1` on `[-S, S]` and `0` off `(-2S, 2S)`, for which headline 1 holds
for every frame `A` and every Schwartz `f`. The cut-off is uniform; the constant
`c₀ = stabConst α₀ A` still degrades like `(1 + ‖A‖²)^{-1/2}`. -/
theorem exists_launch_cutoff_stability {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (f : 𝓢(E3, ℂ)),
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / jw ξ ^ (1 / 2 : ℝ) ≤
          (stabConst α₀ A)⁻¹ ^ 2 * ∫ ξ, jw ξ ^ (1 / 2 : ℝ) * ‖𝓕 (launchOp α ψ A f) ξ‖ ^ 2 := by
  have hα₁ : 0 < α₁ := hα₀.trans_le h01
  obtain ⟨M, hM⟩ := exists_slopeCutoff
  have hlim : Tendsto (fun S => tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ => S ^ 2 / (8 * α₁)) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (tailPoly α₁ M * √(π / (α₀ / 8)))
    simpa [tailConst, Function.comp_def] using h2.mul_const (decayConst (1 / (4 * α₁)))
  have hev := (hlim.eventually (ge_mem_nhds (half_pos (gaussConst_pos hα₀)))).and
    (eventually_ge_atTop (1 : ℝ))
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 hev
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨hsmall, hS1⟩ := hS₀ S hS
  obtain ⟨ψ, hψ, hs, h0⟩ := hM S hS1
  exact ⟨ψ, hs, fun l => ⟨hψ.nonneg l, hψ.le_one l⟩, hψ.eq_one, h0, fun α hα A f =>
    launchOp_stability hα hψ (by linarith) hsmall A f⟩

end MathlibExt.Analysis.Scattering.FrozenNormalOperatorL2Stability3D
