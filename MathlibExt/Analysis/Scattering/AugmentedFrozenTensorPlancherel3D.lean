/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D

/-!
# Frozen 2-tensor normal operator: Plancherel form and coercivity (BR-10b-2)

For one fixed `λ > 0` this file builds, on Schwartz 2-tensor fields `h = (hᵢⱼ)` on `ℝ³`, the
frozen 2-tensor normal operator `N^{(2)}_λ` of the line family `D = (cos θ, sin θ, s)` (the 2-tensor
version of #1531's `frozenNormalOp`), an order `-1` penalty `L`, and the augmented operator
`P_λ = N^{(2)}_λ + L`, and proves, for every **symmetric** Schwartz field `h`:

* `augmented_quadratic_form_eq` (Plancherel identity): `⟨h, P_λ h⟩ = ∫ Q_aug(ξ; ĥ(ξ)) dξ`, where
  `Q_aug = ⟨σ₂(ξ) Re ĥ, Re ĥ⟩ + ⟨σ₂(ξ) Im ĥ, Im ĥ⟩ + (1 + ‖ξ‖²)^{-3/2} (‖(Re ĥ)ξ‖² + ‖(Im ĥ)ξ‖²)`
  and `⟨σ₂(ξ) H, H⟩ = tensorSymbolForm λ ξ H` is #1558's form (= #1552's `tensorSymbol λ ξ H H`).
  The frozen part `tensor_quadratic_form_eq` holds for every Schwartz field, symmetric or not.
* `augmented_op_coercive` (`H^{-1/2}` coercivity): `⟨h, P_λ h⟩` is real and
  `c(λ) ∫ ‖ĥ(ξ)‖²_F / √(λ + π²‖ξ‖²) dξ ≤ ⟨h, P_λ h⟩`, with `c(λ) = augConst λ` from #1558.
* `augmented_op_stability` (operator bound): `c(λ) ‖h‖_{H^{-1/2}_λ} ≤ ‖P_λ h‖_{H^{1/2}_λ}`, where
  `‖h‖²_{H^{-1/2}_λ} = ∫ ‖ĥ‖²_F / √(λ + π²‖ξ‖²)` and `‖g‖²_{H^{1/2}_λ} = ∫ √(λ + π²‖ξ‖²) ‖ĝ‖²_F`.
  Here `P_λ h` is an `L¹` function (`integrable_augmentedOp`) and `ĝ` is its genuine Fourier
  integral, computed in `fourier_frozenTensorOp`: `𝓕 (N^{(2)}_λ h)ᵢⱼ (ξ) = (σ₂(ξ) ĥ(ξ))ᵢⱼ`.

## Construction

* `(N^{(2)}_λ h)ᵢⱼ (z) = ∫ e^{-s²} e^{-λt²} Dᵢ Dⱼ ⟨h(z + tD) D, D⟩ dt ds dθ` over `θ ∈ (0, 2π]`.
* `L = sym L₀` with `(L₀ h)ᵢⱼ = ∑ₖ 𝓕⁻¹[(1 + ‖ξ‖²)^{-3/2} ξᵢ ξₖ ĥₖⱼ]` (Fourier multipliers built
  with Mathlib's `SchwartzMap.fourierMultiplierCLM`), so `𝓕(L h) = (1 + ‖ξ‖²)^{-3/2} sym(ξ ⊗ ĥξ)`.
  This is exactly SUV's `d^s M δ^s` with `M = (4π²)⁻¹ (1 - Δ/(4π²))^{-3/2}` in Mathlib's Fourier
  convention, and `P_λ` maps symmetric fields to symmetric fields. On symmetric fields the form of
  `L` is `∫ (1 + ‖ξ‖²)^{-3/2} ‖ĥ(ξ)ξ‖²`.

## Proof route

Plancherel along each line (#1531's `shift_parseval` applied to `f_D = ⟨h D, D⟩`, with
`𝓕 f_D = ⟨ĥ D, D⟩`), two Fubini swaps, and the Gaussian `t`-integral turn `⟨h, N^{(2)}_λ h⟩` into
`∫ ⟨σ₂ Re ĥ, Re ĥ⟩ + ⟨σ₂ Im ĥ, Im ĥ⟩`, using `|⟨ĥ D, D⟩|² = ⟨Re ĥ D, D⟩² + ⟨Im ĥ D, D⟩²`.
The penalty is handled by Mathlib's Schwartz Plancherel (`integral_inner_fourier_fourier`).
Coercivity is #1558's pointwise `tensor_symbol_augmented_lower` applied to `Re ĥ(ξ)` and `Im ĥ(ξ)`,
which are symmetric because `h` is. The operator bound computes `𝓕(P_λ h)` (Fubini plus the
translation rule `fourierIntegral_comp_add_right`), then applies Cauchy-Schwarz pointwise in `ξ`
to the coercivity: `c ‖ĥ‖²_F / r ≤ Re ⟨ĥ, 𝓕(P h)⟩ ≤ ‖ĥ‖_F ‖𝓕(P h)‖_F`, with `r = √(λ + π²‖ξ‖²)`,
gives `c² ‖ĥ‖²_F / r ≤ r ‖𝓕(P h)‖²_F`.

## Credits and scope

The augmentation and the solenoidal ellipticity are Stefanov-Uhlmann-Vasy, *Inverting the local
geodesic X-ray transform on tensors*, J. Anal. Math. 136 (2018), Prop. 3.3 and Lemmas 3.4-3.5
(arXiv 1410.5145); the front-face model is Uhlmann-Vasy, Invent. Math. 205 (2016) (arXiv
1210.2084), Lemma 3.5, as in #1531. This file is the frozen constant-coefficient model at one
boundary point: no curved metric, no `x`-dependence, no scattering calculus, no gauge
reconstruction. The constant `c(λ)` is #1558's: a fixed number for `λ ≥ π²` and of order
`λ^{3/2}` as `λ → 0`. Fields are complex Schwartz; the `H^{±1/2}_λ` norms are the weighted
Fourier ones above (Mathlib convention, physical frequency `2πξ`), not Mathlib's `Sobolev` API.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D

open MeasureTheory Real
open scoped ComplexConjugate SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D

/-! ## Part 1: tensor fields and the direction functions -/

/-- A (complex) 2-tensor field on `ℝ³` with Schwartz components `h i j`. -/
abbrev TensorField := Fin 3 → Fin 3 → 𝓢(E3, ℂ)

/-- The direction function `f_D(y) = ⟨h(y) D, D⟩ = ∑ᵢⱼ Dᵢ Dⱼ hᵢⱼ(y)`, a Schwartz function. -/
def dirField (h : TensorField) (D : E3) : 𝓢(E3, ℂ) :=
  ∑ i, ∑ j, ((D i * D j : ℝ) : ℂ) • h i j

theorem dirField_apply (h : TensorField) (D : E3) (y : E3) :
    dirField h D y = ∑ i, ∑ j, ((D i * D j : ℝ) : ℂ) * h i j y := by
  simp [dirField]

theorem fourier_dirField (h : TensorField) (D : E3) (ξ : E3) :
    𝓕 (dirField h D : E3 → ℂ) ξ = ∑ i, ∑ j, ((D i * D j : ℝ) : ℂ) * 𝓕 (h i j : E3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe]
  simp [dirField, FourierTransform.fourier_sum, SchwartzMap.fourier_coe]


/-- The Fourier matrix `Ĥ(ξ)ᵢⱼ = 𝓕 hᵢⱼ (ξ)`. -/
def fourierMat (h : TensorField) (ξ : E3) : Fin 3 → Fin 3 → ℂ := fun i j => 𝓕 (h i j : E3 → ℂ) ξ

/-- Real part of a complex `3 × 3` matrix. -/
def matRe (A : Fin 3 → Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (A i j).re

/-- Imaginary part of a complex `3 × 3` matrix. -/
def matIm (A : Fin 3 → Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (A i j).im

/-- Real part of the Fourier matrix. -/
def reMat (h : TensorField) (ξ : E3) : Matrix (Fin 3) (Fin 3) ℝ := matRe (fourierMat h ξ)

/-- Imaginary part of the Fourier matrix. -/
def imMat (h : TensorField) (ξ : E3) : Matrix (Fin 3) (Fin 3) ℝ := matIm (fourierMat h ξ)

/-- `⟨A D, D⟩ = ∑ᵢⱼ Dᵢ Dⱼ Aᵢⱼ` for a complex matrix `A`. -/
def dirSum (A : Fin 3 → Fin 3 → ℂ) (D : E3) : ℂ := ∑ i, ∑ j, ((D i * D j : ℝ) : ℂ) * A i j

theorem norm_sq_dirSum (A : Fin 3 → Fin 3 → ℂ) (D : E3) :
    ‖dirSum A D‖ ^ 2 = bil (matRe A) D D ^ 2 + bil (matIm A) D D ^ 2 := by
  rw [dirSum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (∑ i, ∑ j, ((D i * D j : ℝ) : ℂ) * A i j).re = bil (matRe A) D D := by
    simp only [Complex.re_sum, Complex.re_ofReal_mul, bil, matRe]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have him : (∑ i, ∑ j, ((D i * D j : ℝ) : ℂ) * A i j).im = bil (matIm A) D D := by
    simp only [Complex.im_sum, Complex.im_ofReal_mul, bil, matIm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hre, him]; ring

theorem fourier_dirField_eq_dirSum (h : TensorField) (D ξ : E3) :
    𝓕 (dirField h D : E3 → ℂ) ξ = dirSum (fourierMat h ξ) D := by
  rw [fourier_dirField]; rfl

theorem norm_sq_fourier_dirField (h : TensorField) (D ξ : E3) :
    ‖𝓕 (dirField h D : E3 → ℂ) ξ‖ ^ 2 = bil (reMat h ξ) D D ^ 2 + bil (imMat h ξ) D D ^ 2 := by
  rw [fourier_dirField_eq_dirSum, norm_sq_dirSum]; rfl

/-! ## Part 2: size bounds -/

theorem abs_lineDir_mul_le (θ s : ℝ) (i j : Fin 3) :
    |lineDir θ s i * lineDir θ s j| ≤ 1 + s ^ 2 := by
  have hi := lineDir_sq_le θ s i
  have hj := lineDir_sq_le θ s j
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (lineDir θ s i + lineDir θ s j),
    sq_nonneg (lineDir θ s i - lineDir θ s j)]

/-- Pointwise size of the components. -/
def compNorm (h : TensorField) (y : E3) : ℝ := ∑ i, ∑ j, ‖h i j y‖

theorem norm_dirSum_le (a : Fin 3 → Fin 3 → ℂ) (θ s : ℝ) :
    ‖∑ i, ∑ j, ((lineDir θ s i * lineDir θ s j : ℝ) : ℂ) * a i j‖ ≤
      (1 + s ^ 2) * ∑ i, ∑ j, ‖a i j‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_lineDir_mul_le θ s i j) (norm_nonneg _)

theorem norm_dirField_le (h : TensorField) (θ s : ℝ) (y : E3) :
    ‖dirField h (lineDir θ s) y‖ ≤ (1 + s ^ 2) * compNorm h y := by
  rw [dirField_apply, compNorm]; exact norm_dirSum_le _ θ s

/-- Pointwise size of the Fourier components. -/
def fourierNorm (h : TensorField) (ξ : E3) : ℝ := ∑ i, ∑ j, ‖𝓕 (h i j : E3 → ℂ) ξ‖

theorem norm_fourier_dirField_le (h : TensorField) (θ s : ℝ) (ξ : E3) :
    ‖𝓕 (dirField h (lineDir θ s) : E3 → ℂ) ξ‖ ≤ (1 + s ^ 2) * fourierNorm h ξ := by
  rw [fourier_dirField, fourierNorm]; exact norm_dirSum_le _ θ s

theorem continuous_dirField (h : TensorField) {α : Type*} [TopologicalSpace α] {D y : α → E3}
    (hD : Continuous D) (hy : Continuous y) : Continuous fun a => dirField h (D a) (y a) := by
  simp_rw [dirField_apply]
  have hc : ∀ i : Fin 3, Continuous fun a => D a i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp hD
  have hh : ∀ i j, Continuous fun a => h i j (y a) := fun i j => (h i j).continuous.comp hy
  fun_prop

theorem continuous_fourier (f : 𝓢(E3, ℂ)) : Continuous (𝓕 (f : E3 → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous

theorem integrable_fourier (f : 𝓢(E3, ℂ)) : Integrable (𝓕 (f : E3 → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable

theorem continuous_fourier_dirField (h : TensorField) {α : Type*} [TopologicalSpace α]
    {D y : α → E3} (hD : Continuous D) (hy : Continuous y) :
    Continuous fun a => 𝓕 (dirField h (D a) : E3 → ℂ) (y a) := by
  simp_rw [fourier_dirField]
  have hc : ∀ i : Fin 3, Continuous fun a => D a i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp hD
  have hh : ∀ i j, Continuous fun a => 𝓕 (h i j : E3 → ℂ) (y a) := fun i j =>
    (continuous_fourier (h i j)).comp hy
  fun_prop

/-- A uniform bound for the Fourier components. -/
def fourierSup (h : TensorField) : ℝ := ∑ i, ∑ j, ‖(𝓕 (h i j)).toBoundedContinuousFunction‖

theorem fourierNorm_le (h : TensorField) (ξ : E3) : fourierNorm h ξ ≤ fourierSup h := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have := (𝓕 (h i j)).toBoundedContinuousFunction.norm_coe_le_norm ξ
  rw [← SchwartzMap.fourier_coe]
  simpa using this

theorem fourierNorm_nonneg (h : TensorField) (ξ : E3) : 0 ≤ fourierNorm h ξ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem integrable_fourierNorm (h : TensorField) : Integrable (fourierNorm h) := by
  unfold fourierNorm
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (integrable_fourier (h i j)).norm

/-- A uniform bound for the components. -/
def compSup (h : TensorField) : ℝ := ∑ i, ∑ j, ‖(h i j).toBoundedContinuousFunction‖

theorem compNorm_le (h : TensorField) (y : E3) : compNorm h y ≤ compSup h := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simpa using (h i j).toBoundedContinuousFunction.norm_coe_le_norm y

theorem compNorm_nonneg (h : TensorField) (y : E3) : 0 ≤ compNorm h y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem continuous_compNorm (h : TensorField) : Continuous (compNorm h) := by
  unfold compNorm
  have : ∀ i j, Continuous fun y => ‖h i j y‖ := fun i j => (h i j).continuous.norm
  fun_prop

theorem integrable_compNorm (h : TensorField) : Integrable (compNorm h) := by
  unfold compNorm
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (h i j).integrable.norm

/-- The line weight with the polynomial factor `(1 + s²)²` coming from `D ⊗ D` twice. -/
def lineWeight2 (lam : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := (1 + p.2.1 ^ 2) ^ 2 * lineWeight lam p

theorem continuous_lineWeight2 (lam : ℝ) : Continuous (lineWeight2 lam) := by
  unfold lineWeight2; have := continuous_lineWeight lam; fun_prop

theorem lineWeight2_nonneg (lam : ℝ) (p : ℝ × ℝ × ℝ) : 0 ≤ lineWeight2 lam p := by
  unfold lineWeight2; have := lineWeight_nonneg lam p; positivity

theorem integrable_lineWeight2 {lam : ℝ} (hlam : 0 < lam) :
    Integrable (lineWeight2 lam) paramMeasure := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))) :=
    integrable_const _
  have hs : Integrable (fun s : ℝ => 16 * Real.exp (-(1 / 2) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 16
  have ht : Integrable (fun t : ℝ => Real.exp (-lam * t ^ 2)) := integrable_exp_neg_mul_sq hlam
  have h2 : Integrable (fun q : ℝ × ℝ => 16 * Real.exp (-(1 / 2) * q.1 ^ 2) *
      Real.exp (-lam * q.2 ^ 2)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact hs.mul_prod ht
  have h3 := h1.mul_prod h2
  unfold paramMeasure
  refine h3.mono' (continuous_lineWeight2 lam).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lineWeight2_nonneg lam p), one_mul]
  unfold lineWeight2 lineWeight
  have := one_add_sq_sq_le p.2.1
  have he : 0 ≤ Real.exp (-lam * p.2.2 ^ 2) := (Real.exp_pos _).le
  nlinarith

/-! ## Part 3: the parameter integral against a direction-dependent factor -/

theorem paramMeasure_eq :
    paramMeasure = (volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod (volume.prod volume) := by
  rw [paramMeasure, Measure.volume_eq_prod]

/-- The `t`-integral of the weighted phase against a factor `g(θ, s)` that does not depend on `t`
leaves the explicit `(θ, s)` density of `tensorSymbolForm`. -/
theorem integral_weight_phase_mul {lam : ℝ} (hlam : 0 < lam) (ξ : E3) (g : ℝ × ℝ → ℝ)
    (hg : Continuous g) (C : ℝ) (hgC : ∀ q, |g q| ≤ C * (1 + q.2 ^ 2) ^ 2) :
    ∫ p, (lineWeight lam p : ℂ) * (linePhase ξ p * (g (p.1, p.2.1) : ℂ)) ∂paramMeasure =
      ((∫ q, Real.exp (-q.2 ^ 2) * (√(π / lam) *
        Real.exp (-π ^ 2 * inner ℝ (lineDir q.1 q.2) ξ ^ 2 / lam)) * g q ∂angleMeasure : ℝ) :
          ℂ) := by
  set F : ℝ × ℝ × ℝ → ℂ := fun p =>
    (lineWeight lam p : ℂ) * (linePhase ξ p * (g (p.1, p.2.1) : ℂ)) with hF
  have hFc : Continuous F := by
    have h1 : Continuous fun p : ℝ × ℝ × ℝ => g (p.1, p.2.1) := hg.comp (by fun_prop)
    have h2 := continuous_lineWeight lam
    have h3 := continuous_linePhase ξ
    fun_prop
  have hFi : Integrable F paramMeasure := by
    refine ((integrable_lineWeight2 hlam).mul_const C).mono' hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [hF, norm_mul, norm_mul, norm_linePhase, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (lineWeight_nonneg lam p), one_mul]
    have := hgC (p.1, p.2.1)
    have hw := lineWeight_nonneg lam p
    unfold lineWeight2
    nlinarith
  have hmp := measurePreserving_prodAssoc (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))
    (volume : Measure ℝ) (volume : Measure ℝ)
  rw [paramMeasure_eq] at hFi ⊢
  rw [← hmp.integral_comp' F]
  have hFi' : Integrable (fun x => F (MeasurableEquiv.prodAssoc x))
      (((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod volume).prod volume) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 hFi
  unfold angleMeasure
  rw [integral_prod _ hFi', ← integral_complex_ofReal]
  congr 1; funext q
  have h := gaussian_t_integral hlam (inner ℝ (lineDir q.1 q.2) ξ)
  simp only [hF, MeasurableEquiv.prodAssoc, Equiv.prodAssoc_apply, MeasurableEquiv.coe_mk,
    lineWeight, linePhase]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← h, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_mul_const]
  congr 1; funext t; push_cast; ring

/-! ## Part 4: the frozen 2-tensor normal operator and its Plancherel form -/

/-- **Frozen 2-tensor normal operator** `N^{(2)}_λ` on `ℝ³`: with `D = (cos θ, sin θ, s)`,
`(N^{(2)}_λ h)ᵢⱼ (z) = ∫ e^{-s²} e^{-λ t²} Dᵢ Dⱼ ⟨h(z + t D) D, D⟩ dt ds dθ`, the 2-tensor
analogue of `frozenNormalOp` (`I*I` for the line family, frozen at the boundary point). -/
def frozenTensorOp (lam : ℝ) (h : TensorField) (i j : Fin 3) (z : E3) : ℂ :=
  ∫ p, (lineWeight lam p : ℂ) * (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) *
    dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1)) ∂paramMeasure

/-- The `L²` pairing `⟨h, g⟩ = ∫ ∑ᵢⱼ conj (hᵢⱼ) gᵢⱼ` of a tensor field with a tensor function. -/
def tensorPairing (h : TensorField) (g : Fin 3 → Fin 3 → E3 → ℂ) : ℂ :=
  ∫ z, ∑ i, ∑ j, conj (h i j z) * g i j z

theorem continuous_lineDir_param :
    Continuous fun p : ℝ × ℝ × ℝ => lineDir p.1 p.2.1 :=
  continuous_lineDir.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))

theorem continuous_lineDir_snd :
    Continuous fun q : E3 × (ℝ × ℝ × ℝ) => lineDir q.2.1 q.2.2.1 :=
  continuous_lineDir_param.comp continuous_snd

theorem integrable_frozenTensorOp_integrand {lam : ℝ} (hlam : 0 < lam) (h : TensorField)
    (i j : Fin 3) (z : E3) :
    Integrable (fun p => (lineWeight lam p : ℂ) *
      (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) *
        dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1))) paramMeasure := by
  refine ((integrable_lineWeight2 hlam).mul_const (compSup h)).mono' ?_
    (Filter.Eventually.of_forall fun p => ?_)
  · have h1 : Continuous fun p : ℝ × ℝ × ℝ =>
        dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1) :=
      continuous_dirField h continuous_lineDir_param
        (continuous_lineShift.comp (Continuous.prodMk continuous_const continuous_id))
    have h2 : Continuous fun p : ℝ × ℝ × ℝ => lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_lineDir_param).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_lineDir_param)
    have h3 := continuous_lineWeight lam
    exact ((Complex.continuous_ofReal.comp h3).mul
      ((Complex.continuous_ofReal.comp h2).mul h1)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (lineWeight_nonneg lam p)]
    have h1 := abs_lineDir_mul_le p.1 p.2.1 i j
    have h2 := (norm_dirField_le h p.1 p.2.1 (z + p.2.2 • lineDir p.1 p.2.1)).trans
      (mul_le_mul_of_nonneg_left (compNorm_le h _) (by positivity))
    have hw := lineWeight_nonneg lam p
    have h4 : |lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j| *
        ‖dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1)‖ ≤
          (1 + p.2.1 ^ 2) * ((1 + p.2.1 ^ 2) * compSup h) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc lineWeight lam p * (|lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j| *
          ‖dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1)‖)
        ≤ lineWeight lam p * ((1 + p.2.1 ^ 2) * ((1 + p.2.1 ^ 2) * compSup h)) :=
          mul_le_mul_of_nonneg_left h4 hw
      _ = lineWeight2 lam p * compSup h := by unfold lineWeight2; ring

theorem conj_dirField (h : TensorField) (D : E3) (z : E3) :
    conj (dirField h D z) = ∑ i, ∑ j, ((D i * D j : ℝ) : ℂ) * conj (h i j z) := by
  rw [dirField_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal]

/-- Pointwise in `z`: the tensor pairing integrand is the line integral of
`conj (f_D z) f_D (z + t D)`. -/
theorem sum_conj_mul_frozenTensorOp {lam : ℝ} (hlam : 0 < lam) (h : TensorField) (z : E3) :
    ∑ i, ∑ j, conj (h i j z) * frozenTensorOp lam h i j z =
      ∫ p, (lineWeight lam p : ℂ) * (conj (dirField h (lineDir p.1 p.2.1) z) *
        dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1)) ∂paramMeasure := by
  unfold frozenTensorOp
  have hI : ∀ i j, Integrable (fun p : ℝ × ℝ × ℝ => conj (h i j z) * ((lineWeight lam p : ℂ) *
      (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) *
        dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1)))) paramMeasure :=
    fun i j => (integrable_frozenTensorOp_integrand hlam h i j z).const_mul _
  simp_rw [← MeasureTheory.integral_const_mul]
  calc _ = ∑ i, ∫ p, ∑ j, conj (h i j z) * ((lineWeight lam p : ℂ) *
        (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) *
          dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1))) ∂paramMeasure :=
        Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hI i j).symm
    _ = ∫ p, ∑ i, ∑ j, conj (h i j z) * ((lineWeight lam p : ℂ) *
        (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) *
          dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1))) ∂paramMeasure :=
        (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j).symm
    _ = _ := by
        congr 1; funext p
        simp only [conj_dirField, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integral_weight_phase_dirSum {lam : ℝ} (hlam : 0 < lam) (M : Fin 3 → Fin 3 → ℂ)
    (ξ : E3) :
    ∫ p, (lineWeight lam p : ℂ) * (linePhase ξ p *
      ((‖dirSum M (lineDir p.1 p.2.1)‖ ^ 2 : ℝ) : ℂ)) ∂paramMeasure =
      ((tensorSymbolForm lam ξ (matRe M) + tensorSymbolForm lam ξ (matIm M) : ℝ) : ℂ) := by
  set A := matRe M
  set B := matIm M
  set g : ℝ × ℝ → ℝ := fun q => bil A (lineDir q.1 q.2) (lineDir q.1 q.2) ^ 2 +
    bil B (lineDir q.1 q.2) (lineDir q.1 q.2) ^ 2 with hg
  have hgc : Continuous g := by
    have h1 := (continuous_bil A).comp continuous_lineDir
    have h2 := (continuous_bil B).comp continuous_lineDir
    exact (h1.pow 2).add (h2.pow 2)
  set KA : ℝ := ∑ i, ∑ j, |A i j|
  set KB : ℝ := ∑ i, ∑ j, |B i j|
  have hgC : ∀ q, |g q| ≤ (KA ^ 2 + KB ^ 2) * (1 + q.2 ^ 2) ^ 2 := by
    intro q
    have ha := abs_bil_lineDir_le A q.1 q.2
    have hb := abs_bil_lineDir_le B q.1 q.2
    have ha2 : bil A (lineDir q.1 q.2) (lineDir q.1 q.2) ^ 2 ≤ (KA * (1 + q.2 ^ 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : bil B (lineDir q.1 q.2) (lineDir q.1 q.2) ^ 2 ≤ (KB * (1 + q.2 ^ 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hrw : ∀ p : ℝ × ℝ × ℝ, ‖dirSum M (lineDir p.1 p.2.1)‖ ^ 2 =
      g (p.1, p.2.1) := fun p => norm_sq_dirSum M _
  simp_rw [hrw]
  rw [integral_weight_phase_mul hlam ξ g hgc _ hgC]
  congr 1
  unfold tensorSymbolForm
  rw [← integral_add (integrable_tensorIntegrand hlam ξ A) (integrable_tensorIntegrand hlam ξ B)]
  congr 1; funext q
  simp only [hg, tensorIntegrand]
  ring

theorem integral_weight_phase_normSq {lam : ℝ} (hlam : 0 < lam) (h : TensorField) (ξ : E3) :
    ∫ p, (lineWeight lam p : ℂ) * (linePhase ξ p *
      ((‖𝓕 (dirField h (lineDir p.1 p.2.1) : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ)) ∂paramMeasure =
      ((tensorSymbolForm lam ξ (reMat h ξ) + tensorSymbolForm lam ξ (imMat h ξ) : ℝ) : ℂ) := by
  simp_rw [fourier_dirField_eq_dirSum]
  exact integral_weight_phase_dirSum hlam (fourierMat h ξ) ξ

theorem integrable_pair_line {lam : ℝ} (hlam : 0 < lam) (h : TensorField) :
    Integrable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      (lineWeight lam q.2 : ℂ) * (conj (dirField h (lineDir q.2.1 q.2.2.1) q.1) *
        dirField h (lineDir q.2.1 q.2.2.1) (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)))
      (volume.prod paramMeasure) := by
  refine (((integrable_compNorm h).mul_const (compSup h)).mul_prod
    (integrable_lineWeight2 hlam)).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · have h1 := continuous_dirField h continuous_lineDir_snd continuous_lineShift
    have h2 := continuous_dirField h continuous_lineDir_snd continuous_fst
    have h3 : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => lineWeight lam q.2 :=
      (continuous_lineWeight lam).comp continuous_snd
    exact ((Complex.continuous_ofReal.comp h3).mul
      ((Complex.continuous_conj.comp h2).mul h1)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (lineWeight_nonneg lam _), RCLike.norm_conj]
    have h1 := norm_dirField_le h q.2.1 q.2.2.1 q.1
    have h2 := (norm_dirField_le h q.2.1 q.2.2.1
      (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)).trans
      (mul_le_mul_of_nonneg_left (compNorm_le h _) (by positivity))
    have hw := lineWeight_nonneg lam q.2
    have h4 := mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg (by positivity) (compNorm_nonneg h q.1))
    calc lineWeight lam q.2 * (‖dirField h (lineDir q.2.1 q.2.2.1) q.1‖ *
          ‖dirField h (lineDir q.2.1 q.2.2.1) (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)‖)
        ≤ lineWeight lam q.2 * ((1 + q.2.2.1 ^ 2) * compNorm h q.1 *
            ((1 + q.2.2.1 ^ 2) * compSup h)) := mul_le_mul_of_nonneg_left h4 hw
      _ = compNorm h q.1 * compSup h * lineWeight2 lam q.2 := by unfold lineWeight2; ring


theorem integrable_line_fourier {lam : ℝ} (hlam : 0 < lam) (h : TensorField) :
    Integrable (fun q : (ℝ × ℝ × ℝ) × E3 =>
      (lineWeight lam q.1 : ℂ) * (linePhase q.2 q.1 *
        ((‖𝓕 (dirField h (lineDir q.1.1 q.1.2.1) : E3 → ℂ) q.2‖ ^ 2 : ℝ) : ℂ)))
      (paramMeasure.prod volume) := by
  refine ((integrable_lineWeight2 hlam).mul_prod
    ((integrable_fourierNorm h).mul_const (fourierSup h))).mono' ?_
    (Filter.Eventually.of_forall fun q => ?_)
  · have hF := continuous_fourier_dirField h
      (continuous_lineDir_param.comp continuous_fst) continuous_snd
    have hph : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => linePhase q.2 q.1 := by
      unfold linePhase
      have : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => inner ℝ (lineDir q.1.1 q.1.2.1) q.2 :=
        (continuous_lineDir_param.comp continuous_fst).inner continuous_snd
      fun_prop
    have hw : Continuous fun q : (ℝ × ℝ × ℝ) × E3 => lineWeight lam q.1 :=
      (continuous_lineWeight lam).comp continuous_fst
    exact ((Complex.continuous_ofReal.comp hw).mul (hph.mul
      (Complex.continuous_ofReal.comp (hF.norm.pow 2)))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_linePhase, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (lineWeight_nonneg lam _),
      abs_of_nonneg (by positivity), one_mul]
    have h1 := norm_fourier_dirField_le h q.1.1 q.1.2.1 q.2
    have h2 := fourierNorm_le h q.2
    have h3 := fourierNorm_nonneg h q.2
    have hw := lineWeight_nonneg lam q.1
    have h5 : ‖𝓕 (dirField h (lineDir q.1.1 q.1.2.1) : E3 → ℂ) q.2‖ ^ 2 ≤
        (1 + q.1.2.1 ^ 2) ^ 2 * (fourierNorm h q.2 * fourierSup h) := by
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h6
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sq]; exact mul_le_mul_of_nonneg_left h2 h3
    calc lineWeight lam q.1 * ‖𝓕 (dirField h (lineDir q.1.1 q.1.2.1) : E3 → ℂ) q.2‖ ^ 2
        ≤ lineWeight lam q.1 * ((1 + q.1.2.1 ^ 2) ^ 2 * (fourierNorm h q.2 * fourierSup h)) :=
          mul_le_mul_of_nonneg_left h5 hw
      _ = lineWeight2 lam q.1 * (fourierNorm h q.2 * fourierSup h) := by
          unfold lineWeight2; ring


/-- **Plancherel form of the frozen 2-tensor operator:** for every Schwartz tensor field `h`,
`⟨h, N^{(2)}_λ h⟩ = ∫ [⟨σ₂(ξ) Re ĥ, Re ĥ⟩ + ⟨σ₂(ξ) Im ĥ, Im ĥ⟩] dξ`, with the explicit
quadratic form `tensorSymbolForm` of #1558 (`= tensorSymbol λ ξ H H` of #1552). -/
theorem tensor_quadratic_form_eq {lam : ℝ} (hlam : 0 < lam) (h : TensorField) :
    tensorPairing h (frozenTensorOp lam h) =
      ((∫ ξ, (tensorSymbolForm lam ξ (reMat h ξ) + tensorSymbolForm lam ξ (imMat h ξ)) : ℝ) :
        ℂ) := by
  unfold tensorPairing
  simp_rw [sum_conj_mul_frozenTensorOp hlam h]
  have hint1 := integrable_pair_line hlam h
  rw [integral_integral_swap hint1]
  simp_rw [MeasureTheory.integral_const_mul]
  -- Plancherel along each line
  have hstep2 : ∀ p : ℝ × ℝ × ℝ,
      ∫ z, conj (dirField h (lineDir p.1 p.2.1) z) *
        dirField h (lineDir p.1 p.2.1) (z + p.2.2 • lineDir p.1 p.2.1) =
        ∫ ξ, linePhase ξ p *
          ((‖𝓕 (dirField h (lineDir p.1 p.2.1) : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [shift_parseval]
    congr 1; funext ξ
    simp only [linePhase, real_inner_smul_left]
    push_cast; ring_nf
  simp_rw [hstep2, ← MeasureTheory.integral_const_mul]
  have hint2 := integrable_line_fourier hlam h
  rw [integral_integral_swap hint2, ← integral_complex_ofReal]
  congr 1; funext ξ
  exact integral_weight_phase_normSq hlam h ξ

/-! ## Part 5: the penalty operator (an order `-1` Fourier multiplier) -/

/-- The penalty weight `(1 + ‖ξ‖²)^{-3/2}`. -/
def penaltyWeight (ξ : E3) : ℝ := (1 + ‖ξ‖ ^ 2) ^ (-(3 / 2) : ℝ)

theorem penaltyWeight_eq (ξ : E3) :
    penaltyWeight ξ = 1 / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [penaltyWeight, Real.rpow_neg hpos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

theorem penaltyWeight_nonneg (ξ : E3) : 0 ≤ penaltyWeight ξ := by
  unfold penaltyWeight; positivity

/-- The penalty multiplier `(1 + ‖ξ‖²)^{-3/2} ξᵢ ξₖ`. -/
def penaltyMult (i k : Fin 3) (ξ : E3) : ℝ := penaltyWeight ξ * (ξ i * ξ k)

theorem hasTemperateGrowth_penaltyMult (i k : Fin 3) : (penaltyMult i k).HasTemperateGrowth := by
  have hi : (fun ξ : E3 => ξ i).HasTemperateGrowth :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasTemperateGrowth
  have hk : (fun ξ : E3 => ξ k).HasTemperateGrowth :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasTemperateGrowth
  have hw : penaltyWeight.HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow E3 _
  unfold penaltyMult
  fun_prop

/-- The unsymmetrized half `(L₀ h)ᵢⱼ = ∑ₖ 𝓕⁻¹[(1 + ‖ξ‖²)^{-3/2} ξᵢ ξₖ 𝓕 hₖⱼ]` of the penalty. -/
def penaltyHalf (h : TensorField) (i j : Fin 3) : 𝓢(E3, ℂ) :=
  ∑ k, SchwartzMap.fourierMultiplierCLM ℂ (penaltyMult i k) (h k j)

/-- **The penalty operator** `L = sym L₀`: `(L h)ᵢⱼ = ½ ((L₀ h)ᵢⱼ + (L₀ h)ⱼᵢ)`, with symbol
`(1 + ‖ξ‖²)^{-3/2} sym(ξ ⊗ ĥ ξ)`. This is SUV's `d^s M δ^s` with
`M = (4π²)⁻¹ (1 - Δ/(4π²))^{-3/2}` in Mathlib's Fourier convention, and
`⟨h, L h⟩ = ∫ (1 + ‖ξ‖²)^{-3/2} ‖ĥ(ξ) ξ‖² dξ` for symmetric `h`. -/
def penaltyOp (h : TensorField) (i j : Fin 3) : 𝓢(E3, ℂ) :=
  (1 / 2 : ℂ) • (penaltyHalf h i j + penaltyHalf h j i)

theorem fourier_fourierMultiplier {g : E3 → ℝ} (hg : g.HasTemperateGrowth) (f : 𝓢(E3, ℂ))
    (ξ : E3) :
    𝓕 (SchwartzMap.fourierMultiplierCLM ℂ g f : E3 → ℂ) ξ = (g ξ : ℂ) * 𝓕 (f : E3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.fourier_coe, Complex.real_smul]

theorem fourier_penaltyHalf (h : TensorField) (i j : Fin 3) (ξ : E3) :
    𝓕 (penaltyHalf h i j : E3 → ℂ) ξ =
      ∑ k, (penaltyMult i k ξ : ℂ) * 𝓕 (h k j : E3 → ℂ) ξ := by
  rw [← SchwartzMap.fourier_coe]
  simp only [penaltyHalf, FourierTransform.fourier_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [SchwartzMap.fourier_coe, fourier_fourierMultiplier (hasTemperateGrowth_penaltyMult i k)]

theorem fourier_penaltyOp (h : TensorField) (i j : Fin 3) (ξ : E3) :
    𝓕 (penaltyOp h i j : E3 → ℂ) ξ =
      (1 / 2 : ℂ) * (∑ k, (penaltyMult i k ξ : ℂ) * 𝓕 (h k j : E3 → ℂ) ξ +
        ∑ k, (penaltyMult j k ξ : ℂ) * 𝓕 (h k i : E3 → ℂ) ξ) := by
  rw [← fourier_penaltyHalf, ← fourier_penaltyHalf, ← SchwartzMap.fourier_coe,
    ← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
  simp [penaltyOp, FourierTransform.fourier_add, FourierSMul.fourier_smul, mul_add]

theorem integrable_conj_mul (f g : 𝓢(E3, ℂ)) : Integrable fun z => conj (f z) * g z := by
  refine g.integrable.bdd_mul (c := ‖f.toBoundedContinuousFunction‖)
    (Complex.continuous_conj.comp f.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [RCLike.norm_conj]
  simpa using f.toBoundedContinuousFunction.norm_coe_le_norm z

theorem integral_conj_mul_eq_fourier (f g : 𝓢(E3, ℂ)) :
    ∫ z, conj (f z) * g z = ∫ ξ, conj (𝓕 (f : E3 → ℂ) ξ) * 𝓕 (g : E3 → ℂ) ξ := by
  have h := SchwartzMap.integral_inner_fourier_fourier f g
  simp only [RCLike.inner_apply] at h
  simp_rw [mul_comm (conj _), ← SchwartzMap.fourier_coe]
  exact h.symm

/-- A tensor field is symmetric when `hᵢⱼ = hⱼᵢ`. -/
def TensorField.IsSymm (h : TensorField) : Prop := ∀ i j, h i j = h j i

theorem reMat_isSymm {h : TensorField} (hh : h.IsSymm) (ξ : E3) : (reMat h ξ).IsSymm := by
  ext i j; simp [reMat, matRe, fourierMat, hh i j]

theorem imMat_isSymm {h : TensorField} (hh : h.IsSymm) (ξ : E3) : (imMat h ξ).IsSymm := by
  ext i j; simp [imMat, matIm, fourierMat, hh i j]

theorem sum_conj_fourier_penalty {h : TensorField} (hh : h.IsSymm) (ξ : E3) :
    ∑ i, ∑ j, conj (𝓕 (h i j : E3 → ℂ) ξ) * 𝓕 (penaltyOp h i j : E3 → ℂ) ξ =
      ((penaltyWeight ξ * (mulVecSq (reMat h ξ) ξ + mulVecSq (imMat h ξ) ξ) : ℝ) : ℂ) := by
  simp_rw [fourier_penaltyOp]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  have h10 := hh 1 0
  have h20 := hh 2 0
  have h21 := hh 2 1
  simp only [reMat, imMat, matRe, matIm, fourierMat, mulVecSq, penaltyMult, Fin.sum_univ_three,
    h10, h20, h21]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem integrable_conj_mul_fourier (f g : 𝓢(E3, ℂ)) :
    Integrable fun ξ => conj (𝓕 (f : E3 → ℂ) ξ) * 𝓕 (g : E3 → ℂ) ξ := by
  simpa [SchwartzMap.fourier_coe] using integrable_conj_mul (𝓕 f) (𝓕 g)

/-- **Plancherel form of the penalty:** for a symmetric Schwartz tensor field,
`⟨h, L h⟩ = ∫ (1 + ‖ξ‖²)^{-3/2} (‖(Re ĥ) ξ‖² + ‖(Im ĥ) ξ‖²) dξ`. -/
theorem penalty_quadratic_form_eq {h : TensorField} (hh : h.IsSymm) :
    tensorPairing h (fun i j => penaltyOp h i j) =
      ((∫ ξ, penaltyWeight ξ * (mulVecSq (reMat h ξ) ξ + mulVecSq (imMat h ξ) ξ) : ℝ) : ℂ) := by
  unfold tensorPairing
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_conj_mul (h i j) (penaltyOp h i j)]
  simp_rw [integral_finsetSum _ fun j _ => integrable_conj_mul _ (penaltyOp h _ j),
    integral_conj_mul_eq_fourier]
  simp_rw [← integral_finsetSum _ fun j _ => integrable_conj_mul_fourier _ (penaltyOp h _ j)]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_conj_mul_fourier (h i j) (penaltyOp h i j), ← integral_complex_ofReal]
  congr 1; funext ξ
  exact sum_conj_fourier_penalty hh ξ

theorem integrable_penaltyForm {h : TensorField} (hh : h.IsSymm) :
    Integrable fun ξ => penaltyWeight ξ * (mulVecSq (reMat h ξ) ξ + mulVecSq (imMat h ξ) ξ) := by
  have hc : Integrable fun ξ => ∑ i, ∑ j,
      conj (𝓕 (h i j : E3 → ℂ) ξ) * 𝓕 (penaltyOp h i j : E3 → ℂ) ξ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_conj_mul_fourier (h i j) (penaltyOp h i j)
  simp_rw [sum_conj_fourier_penalty hh] at hc
  exact hc.re.congr (Filter.Eventually.of_forall fun ξ => RCLike.ofReal_re _)

theorem integrable_tensorForm {lam : ℝ} (hlam : 0 < lam) (h : TensorField) :
    Integrable fun ξ =>
      tensorSymbolForm lam ξ (reMat h ξ) + tensorSymbolForm lam ξ (imMat h ξ) := by
  have hc := (integrable_line_fourier hlam h).integral_prod_right
  simp_rw [integral_weight_phase_normSq hlam h] at hc
  exact hc.re.congr (Filter.Eventually.of_forall fun ξ => RCLike.ofReal_re _)

/-! ## Part 6: the augmented operator, its Plancherel form and coercivity -/

/-- **The augmented operator** `P_λ h = N^{(2)}_λ h + L h`. -/
def augmentedOp (lam : ℝ) (h : TensorField) (i j : Fin 3) (z : E3) : ℂ :=
  frozenTensorOp lam h i j z + penaltyOp h i j z

/-- The augmented quadratic form `Q_aug(ξ; ĥ(ξ))`: the frozen symbol form plus the penalty, on the
real and imaginary parts of `ĥ(ξ)`. -/
def augForm (lam : ℝ) (h : TensorField) (ξ : E3) : ℝ :=
  tensorSymbolForm lam ξ (reMat h ξ) + tensorSymbolForm lam ξ (imMat h ξ) +
    penaltyWeight ξ * (mulVecSq (reMat h ξ) ξ + mulVecSq (imMat h ξ) ξ)

theorem integrable_augForm {lam : ℝ} (hlam : 0 < lam) {h : TensorField} (hh : h.IsSymm) :
    Integrable (augForm lam h) :=
  (integrable_tensorForm hlam h).add (integrable_penaltyForm hh)

/-- **Plancherel identity for the augmented operator:** for every symmetric Schwartz 2-tensor field
`h` on `ℝ³` and every `λ > 0`, `⟨h, P_λ h⟩ = ∫ Q_aug(ξ; 𝓕 h(ξ)) dξ`. -/
theorem augmented_quadratic_form_eq {lam : ℝ} (hlam : 0 < lam) {h : TensorField}
    (hh : h.IsSymm) : tensorPairing h (augmentedOp lam h) = ((∫ ξ, augForm lam h ξ : ℝ) : ℂ) := by
  have hN : Integrable fun z => ∑ i, ∑ j, conj (h i j z) * frozenTensorOp lam h i j z := by
    have := (integrable_pair_line hlam h).integral_prod_left
    simp_rw [← sum_conj_mul_frozenTensorOp hlam h] at this
    exact this
  have hL : Integrable fun z => ∑ i, ∑ j, conj (h i j z) * penaltyOp h i j z :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_conj_mul (h i j) (penaltyOp h i j)
  have hsplit : tensorPairing h (augmentedOp lam h) =
      tensorPairing h (frozenTensorOp lam h) + tensorPairing h (fun i j => penaltyOp h i j) := by
    unfold tensorPairing augmentedOp
    rw [← integral_add hN hL]
    congr 1; funext z
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, tensor_quadratic_form_eq hlam h, penalty_quadratic_form_eq hh, ← Complex.ofReal_add,
    ← integral_add (integrable_tensorForm hlam h) (integrable_penaltyForm hh)]
  rfl

/-- `P_λ h` is a symmetric tensor function: `(P_λ h)ᵢⱼ = (P_λ h)ⱼᵢ` (for every field `h`). -/
theorem augmentedOp_symm (lam : ℝ) (h : TensorField) (i j : Fin 3) :
    augmentedOp lam h i j = augmentedOp lam h j i := by
  funext z
  simp only [augmentedOp, frozenTensorOp, penaltyOp, mul_comm (lineDir _ _ i), add_comm]

/-- `‖ĥ(ξ)‖²_F = ‖Re ĥ(ξ)‖²_F + ‖Im ĥ(ξ)‖²_F`. -/
def fourierFrob (h : TensorField) (ξ : E3) : ℝ := ∑ i, ∑ j, ‖𝓕 (h i j : E3 → ℂ) ξ‖ ^ 2

theorem fourierFrob_eq (h : TensorField) (ξ : E3) :
    fourierFrob h ξ = frob (reMat h ξ) + frob (imMat h ξ) := by
  simp only [fourierFrob, frob, reMat, imMat, matRe, matIm, fourierMat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem augForm_lower {lam : ℝ} (hlam : 0 < lam) {h : TensorField} (hh : h.IsSymm) (ξ : E3) :
    augConst lam / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * fourierFrob h ξ ≤ augForm lam h ξ := by
  have hA := tensor_symbol_augmented_lower hlam (reMat_isSymm hh ξ) ξ
  have hB := tensor_symbol_augmented_lower hlam (imMat_isSymm hh ξ) ξ
  rw [fourierFrob_eq, augForm, penaltyWeight_eq]
  have : mulVecSq (reMat h ξ) ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) +
      mulVecSq (imMat h ξ) ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) =
      1 / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) * (mulVecSq (reMat h ξ) ξ + mulVecSq (imMat h ξ) ξ) := by
    ring
  nlinarith

/-- **BR-10b-2: `H^{-1/2}` coercivity of the augmented frozen 2-tensor operator.** For every
`λ > 0` and every symmetric Schwartz 2-tensor field `h` on `ℝ³`, the form `⟨h, P_λ h⟩` is real and
`c(λ) ∫ ‖ĥ(ξ)‖²_F / √(λ + π² ‖ξ‖²) dξ ≤ ⟨h, P_λ h⟩` with `c(λ) = augConst λ > 0`. -/
theorem augmented_op_coercive {lam : ℝ} (hlam : 0 < lam) {h : TensorField} (hh : h.IsSymm) :
    (tensorPairing h (augmentedOp lam h)).im = 0 ∧
    augConst lam * ∫ ξ, fourierFrob h ξ / √(lam + π ^ 2 * ‖ξ‖ ^ 2) ≤
      (tensorPairing h (augmentedOp lam h)).re := by
  rw [augmented_quadratic_form_eq hlam hh, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => ?_)
    (integrable_augForm hlam hh) (Filter.Eventually.of_forall fun ξ => ?_)
  · have := augConst_pos hlam
    have : 0 ≤ fourierFrob h ξ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity
  · have := augForm_lower hlam hh ξ
    calc augConst lam * (fourierFrob h ξ / √(lam + π ^ 2 * ‖ξ‖ ^ 2))
        = augConst lam / √(lam + π ^ 2 * ‖ξ‖ ^ 2) * fourierFrob h ξ := by ring
      _ ≤ augForm lam h ξ := this

/-! ## Part 7: the Fourier transform of the operator and `H^{-1/2} → H^{1/2}` stability -/

/-- The frozen 2-tensor symbol as a matrix map:
`(σ₂(ξ) A)ᵢⱼ = ∫ e^{-s²} e^{-λt²} e^{2πi t ⟨D, ξ⟩} Dᵢ Dⱼ ⟨A D, D⟩`. -/
def symbolOp (lam : ℝ) (ξ : E3) (A : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  ∫ p, (lineWeight lam p : ℂ) * (linePhase ξ p *
    (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) * dirSum A (lineDir p.1 p.2.1)))
    ∂paramMeasure

/-- `∑ᵢⱼ ‖Aᵢⱼ‖`. -/
def matNorm (A : Fin 3 → Fin 3 → ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖

theorem matNorm_nonneg (A : Fin 3 → Fin 3 → ℂ) : 0 ≤ matNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem continuous_dirSum_param (A : Fin 3 → Fin 3 → ℂ) :
    Continuous fun p : ℝ × ℝ × ℝ => dirSum A (lineDir p.1 p.2.1) := by
  unfold dirSum
  have hc : ∀ i : Fin 3, Continuous fun p : ℝ × ℝ × ℝ => lineDir p.1 p.2.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_lineDir_param
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp ((hc i).mul (hc j))).mul continuous_const

theorem norm_symbolOp_integrand_le {lam : ℝ} (ξ : E3) (A : Fin 3 → Fin 3 → ℂ) (i j : Fin 3)
    (p : ℝ × ℝ × ℝ) :
    ‖(lineWeight lam p : ℂ) * (linePhase ξ p *
      (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) * dirSum A (lineDir p.1 p.2.1)))‖ ≤
      lineWeight2 lam p * matNorm A := by
  rw [norm_mul, norm_mul, norm_mul, norm_linePhase, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (lineWeight_nonneg lam p), one_mul]
  have h1 := abs_lineDir_mul_le p.1 p.2.1 i j
  have h2 := norm_dirSum_le A p.1 p.2.1
  have hw := lineWeight_nonneg lam p
  have h4 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  calc lineWeight lam p * (|lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j| *
        ‖dirSum A (lineDir p.1 p.2.1)‖)
      ≤ lineWeight lam p * ((1 + p.2.1 ^ 2) * ((1 + p.2.1 ^ 2) * matNorm A)) :=
        mul_le_mul_of_nonneg_left h4 hw
    _ = lineWeight2 lam p * matNorm A := by unfold lineWeight2 matNorm; ring

theorem integrable_symbolOp_integrand {lam : ℝ} (hlam : 0 < lam) (ξ : E3)
    (A : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) :
    Integrable (fun p => (lineWeight lam p : ℂ) * (linePhase ξ p *
      (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) * dirSum A (lineDir p.1 p.2.1))))
      paramMeasure := by
  refine ((integrable_lineWeight2 hlam).mul_const (matNorm A)).mono' ?_
    (Filter.Eventually.of_forall (norm_symbolOp_integrand_le ξ A i j))
  have h1 := continuous_dirSum_param A
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_lineDir_param).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_lineDir_param)
  exact ((Complex.continuous_ofReal.comp (continuous_lineWeight lam)).mul
    ((continuous_linePhase ξ).mul
      ((Complex.continuous_ofReal.comp h2).mul h1))).aestronglyMeasurable

theorem norm_symbolOp_le {lam : ℝ} (hlam : 0 < lam) (ξ : E3) (A : Fin 3 → Fin 3 → ℂ)
    (i j : Fin 3) :
    ‖symbolOp lam ξ A i j‖ ≤ (∫ p, lineWeight2 lam p ∂paramMeasure) * matNorm A := by
  unfold symbolOp
  rw [← MeasureTheory.integral_mul_const]
  exact norm_integral_le_of_norm_le ((integrable_lineWeight2 hlam).mul_const _)
    (Filter.Eventually.of_forall (norm_symbolOp_integrand_le ξ A i j))

/-- Pointwise Plancherel identity for the symbol: `∑ᵢⱼ conj Aᵢⱼ (σ₂(ξ) A)ᵢⱼ` is the explicit
form. -/
theorem sum_conj_symbolOp {lam : ℝ} (hlam : 0 < lam) (ξ : E3) (A : Fin 3 → Fin 3 → ℂ) :
    ∑ i, ∑ j, conj (A i j) * symbolOp lam ξ A i j =
      ((tensorSymbolForm lam ξ (matRe A) + tensorSymbolForm lam ξ (matIm A) : ℝ) : ℂ) := by
  rw [← integral_weight_phase_dirSum hlam A ξ]
  unfold symbolOp
  simp_rw [← MeasureTheory.integral_const_mul]
  have hI : ∀ i j, Integrable (fun p => conj (A i j) * ((lineWeight lam p : ℂ) * (linePhase ξ p *
      (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) *
        dirSum A (lineDir p.1 p.2.1))))) paramMeasure :=
    fun i j => (integrable_symbolOp_integrand hlam ξ A i j).const_mul _
  rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hI i j).symm,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  congr 1; funext p
  have hc : ∑ i, ∑ j, conj (A i j) * ((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) =
      conj (dirSum A (lineDir p.1 p.2.1)) := by
    rw [dirSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, mul_comm]
  have hn : conj (dirSum A (lineDir p.1 p.2.1)) * dirSum A (lineDir p.1 p.2.1) =
      ((‖dirSum A (lineDir p.1 p.2.1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  calc ∑ i, ∑ j, conj (A i j) * ((lineWeight lam p : ℂ) * (linePhase ξ p *
        (((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ) * dirSum A (lineDir p.1 p.2.1))))
      = (lineWeight lam p : ℂ) * (linePhase ξ p * ((∑ i, ∑ j, conj (A i j) *
          ((lineDir p.1 p.2.1 i * lineDir p.1 p.2.1 j : ℝ) : ℂ)) *
            dirSum A (lineDir p.1 p.2.1))) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hc, hn]

theorem integrable_shift_bound {lam : ℝ} (hlam : 0 < lam) (h : TensorField) :
    Integrable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      lineWeight2 lam q.2 * compNorm h (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1))
      (volume.prod paramMeasure) := by
  have hc : Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
      lineWeight2 lam q.2 * compNorm h (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1) :=
    ((continuous_lineWeight2 lam).comp continuous_snd).mul
      ((continuous_compNorm h).comp continuous_lineShift)
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
  · exact ((integrable_compNorm h).comp_add_right (p.2.2 • lineDir p.1 p.2.1)).const_mul
      (lineWeight2 lam p)
  have heq : (fun p : ℝ × ℝ × ℝ => ∫ z, ‖lineWeight2 lam p *
      compNorm h (z + p.2.2 • lineDir p.1 p.2.1)‖) =
      fun p => lineWeight2 lam p * ∫ z, compNorm h z := by
    funext p
    simp_rw [Real.norm_of_nonneg (mul_nonneg (lineWeight2_nonneg lam p) (compNorm_nonneg h _))]
    rw [MeasureTheory.integral_const_mul,
      integral_add_right_eq_self (fun z => compNorm h z) (p.2.2 • lineDir p.1 p.2.1)]
  rw [heq]
  exact (integrable_lineWeight2 hlam).mul_const _

theorem integrable_frozenTensorOp_prod {lam : ℝ} (hlam : 0 < lam) (h : TensorField)
    (i j : Fin 3) :
    Integrable (fun q : E3 × (ℝ × ℝ × ℝ) => (lineWeight lam q.2 : ℂ) *
      (((lineDir q.2.1 q.2.2.1 i * lineDir q.2.1 q.2.2.1 j : ℝ) : ℂ) *
        dirField h (lineDir q.2.1 q.2.2.1) (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)))
      (volume.prod paramMeasure) := by
  refine (integrable_shift_bound hlam h).mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
  · have h1 := continuous_dirField h continuous_lineDir_snd continuous_lineShift
    have h2 : Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
        lineDir q.2.1 q.2.2.1 i * lineDir q.2.1 q.2.2.1 j :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_lineDir_snd).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_lineDir_snd)
    have h3 : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => lineWeight lam q.2 :=
      (continuous_lineWeight lam).comp continuous_snd
    exact ((Complex.continuous_ofReal.comp h3).mul
      ((Complex.continuous_ofReal.comp h2).mul h1)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (lineWeight_nonneg lam _)]
    have h1 := abs_lineDir_mul_le q.2.1 q.2.2.1 i j
    have h2 := norm_dirField_le h q.2.1 q.2.2.1 (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)
    have hw := lineWeight_nonneg lam q.2
    have h4 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc lineWeight lam q.2 * (|lineDir q.2.1 q.2.2.1 i * lineDir q.2.1 q.2.2.1 j| *
          ‖dirField h (lineDir q.2.1 q.2.2.1) (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1)‖)
        ≤ lineWeight lam q.2 * ((1 + q.2.2.1 ^ 2) *
            ((1 + q.2.2.1 ^ 2) * compNorm h (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1))) :=
          mul_le_mul_of_nonneg_left h4 hw
      _ = lineWeight2 lam q.2 * compNorm h (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1) := by
          unfold lineWeight2; ring

/-- `N^{(2)}_λ h` is an integrable function, so its Fourier transform is an honest integral. -/
theorem integrable_frozenTensorOp {lam : ℝ} (hlam : 0 < lam) (h : TensorField) (i j : Fin 3) :
    Integrable (frozenTensorOp lam h i j) :=
  (integrable_frozenTensorOp_prod hlam h i j).integral_prod_left

/-- **The Fourier transform of the frozen 2-tensor operator** is the symbol acting on `ĥ(ξ)`:
`𝓕 (N^{(2)}_λ h)ᵢⱼ (ξ) = (σ₂(ξ) ĥ(ξ))ᵢⱼ`. -/
theorem fourier_frozenTensorOp {lam : ℝ} (hlam : 0 < lam) (h : TensorField) (i j : Fin 3)
    (ξ : E3) :
    𝓕 (frozenTensorOp lam h i j) ξ = symbolOp lam ξ (fourierMat h ξ) i j := by
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, smul_eq_mul]
  have hint : Integrable (fun q : E3 × (ℝ × ℝ × ℝ) => (𝐞 (-inner ℝ q.1 ξ) : ℂ) *
      ((lineWeight lam q.2 : ℂ) * (((lineDir q.2.1 q.2.2.1 i * lineDir q.2.1 q.2.2.1 j : ℝ) : ℂ) *
        dirField h (lineDir q.2.1 q.2.2.1) (q.1 + q.2.2.2 • lineDir q.2.1 q.2.2.1))))
      (volume.prod paramMeasure) := by
    refine (integrable_frozenTensorOp_prod hlam h i j).norm.mono' ?_
      (Filter.Eventually.of_forall fun q => by rw [norm_mul, Circle.norm_coe, one_mul])
    have hc : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => (𝐞 (-inner ℝ q.1 ξ) : ℂ) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const).neg)
    exact hc.aestronglyMeasurable.mul
      (integrable_frozenTensorOp_prod hlam h i j).aestronglyMeasurable
  unfold frozenTensorOp
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [integral_integral_swap hint]
  unfold symbolOp
  congr 1; funext p
  set D := lineDir p.1 p.2.1
  have htr := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ E3)
    (dirField h D : E3 → ℂ) (p.2.2 • D)) ξ
  simp only [VectorFourier.fourierIntegral, Function.comp_def, innerₗ_apply_apply] at htr
  have hF : 𝓕 (dirField h D : E3 → ℂ) ξ = ∫ v, 𝐞 (-inner ℝ v ξ) • dirField h D v :=
    Real.fourier_eq _ _
  rw [← hF, fourier_dirField_eq_dirSum] at htr
  calc ∫ z, 𝐞 (-inner ℝ z ξ) • ((lineWeight lam p : ℂ) * (((D i * D j : ℝ) : ℂ) *
        dirField h D (z + p.2.2 • D)))
      = (lineWeight lam p : ℂ) * (((D i * D j : ℝ) : ℂ) *
          ∫ z, 𝐞 (-inner ℝ z ξ) • dirField h D (z + p.2.2 • D)) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
        congr 1; funext z
        simp only [Circle.smul_def, smul_eq_mul]; ring
    _ = _ := by
        rw [htr, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, linePhase,
          real_inner_smul_left]
        have he : Complex.exp (↑(2 * π * (p.2.2 * inner ℝ D ξ)) * Complex.I) =
            Complex.exp (2 * ↑π * Complex.I * (↑p.2.2 * ↑(inner ℝ (lineDir p.1 p.2.1) ξ))) := by
          congr 1; push_cast; ring
        rw [he]; ring

theorem integrable_augmentedOp {lam : ℝ} (hlam : 0 < lam) (h : TensorField) (i j : Fin 3) :
    Integrable (augmentedOp lam h i j) :=
  (integrable_frozenTensorOp hlam h i j).add (penaltyOp h i j).integrable

/-- **The Fourier transform of the augmented operator:**
`𝓕 (P_λ h)ᵢⱼ (ξ) = (σ₂(ξ) ĥ(ξ))ᵢⱼ + ∑ₖ (1 + ‖ξ‖²)^{-3/2} ξᵢ ξₖ ĥₖⱼ(ξ)`. -/
theorem fourier_augmentedOp {lam : ℝ} (hlam : 0 < lam) (h : TensorField) (i j : Fin 3)
    (ξ : E3) :
    𝓕 (augmentedOp lam h i j) ξ =
      symbolOp lam ξ (fourierMat h ξ) i j + 𝓕 (penaltyOp h i j : E3 → ℂ) ξ := by
  have hsum : augmentedOp lam h i j = frozenTensorOp lam h i j + (penaltyOp h i j : E3 → ℂ) := by
    funext z; rfl
  have := congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar continuous_inner
    (L := innerₗ E3) (μ := volume) (integrable_frozenTensorOp hlam h i j)
    (penaltyOp h i j).integrable) ξ
  rw [hsum]
  change VectorFourier.fourierIntegral 𝐞 volume (innerₗ E3) _ ξ = _
  rw [this, Pi.add_apply]
  change 𝓕 (frozenTensorOp lam h i j) ξ + 𝓕 (penaltyOp h i j : E3 → ℂ) ξ = _
  rw [fourier_frozenTensorOp hlam h i j ξ]

theorem continuous_fourier_augmentedOp {lam : ℝ} (hlam : 0 < lam) (h : TensorField)
    (i j : Fin 3) : Continuous (𝓕 (augmentedOp lam h i j)) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (L := innerₗ E3) (μ := volume) (integrable_augmentedOp hlam h i j)

/-- Pointwise: the real part of `∑ᵢⱼ conj ĥᵢⱼ 𝓕(P_λ h)ᵢⱼ` is the augmented form. -/
theorem re_sum_conj_fourier_augmentedOp {lam : ℝ} (hlam : 0 < lam) {h : TensorField}
    (hh : h.IsSymm) (ξ : E3) :
    (∑ i, ∑ j, conj (fourierMat h ξ i j) * 𝓕 (augmentedOp lam h i j) ξ).re = augForm lam h ξ := by
  simp_rw [fourier_augmentedOp hlam h, mul_add, Finset.sum_add_distrib]
  rw [sum_conj_symbolOp hlam ξ, show (∑ i, ∑ j, conj (fourierMat h ξ i j) *
      𝓕 (penaltyOp h i j : E3 → ℂ) ξ) = _ from sum_conj_fourier_penalty hh ξ,
    ← Complex.ofReal_add, Complex.ofReal_re]
  rfl

theorem re_sum_conj_sq_le (a b : Fin 3 → Fin 3 → ℂ) :
    (∑ i, ∑ j, conj (a i j) * b i j).re ^ 2 ≤
      (∑ i, ∑ j, ‖a i j‖ ^ 2) * ∑ i, ∑ j, ‖b i j‖ ^ 2 := by
  have h1 : (∑ i, ∑ j, conj (a i j) * b i j).re ≤ ∑ i, ∑ j, ‖a i j‖ * ‖b i j‖ := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, RCLike.norm_conj]
  have h1' : -(∑ i, ∑ j, conj (a i j) * b i j).re ≤ ∑ i, ∑ j, ‖a i j‖ * ‖b i j‖ := by
    rw [← Complex.neg_re, ← Finset.sum_neg_distrib, Complex.re_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_neg, norm_mul, RCLike.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun q => ‖a q.1 q.2‖) (fun q => ‖b q.1 q.2‖)
  simp only [Finset.univ_product_univ.symm, Finset.sum_product] at h2
  have h3 : 0 ≤ ∑ i, ∑ j, ‖a i j‖ * ‖b i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ i, ∑ j, conj (a i j) * b i j).re ^ 2 ≤ (∑ i, ∑ j, ‖a i j‖ * ‖b i j‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, h1⟩) 2
    _ ≤ _ := h2

theorem abs_penaltyMult_le (i k : Fin 3) (ξ : E3) : |penaltyMult i k ξ| ≤ 1 := by
  have hi : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  have hk : |ξ k| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k
  have hik : |ξ i * ξ k| ≤ ‖ξ‖ ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hi hk (abs_nonneg _) (norm_nonneg _)
  have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hs : 1 ≤ √(1 + ‖ξ‖ ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖ξ‖]
  have hw : penaltyWeight ξ * (1 + ‖ξ‖ ^ 2) ≤ 1 := by
    rw [penaltyWeight_eq, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    nlinarith
  rw [penaltyMult, abs_mul, abs_of_nonneg (penaltyWeight_nonneg ξ)]
  have hw0 := penaltyWeight_nonneg ξ
  nlinarith [mul_le_mul_of_nonneg_left hik hw0]

theorem norm_fourier_penaltyHalf_le (h : TensorField) (i j : Fin 3) (ξ : E3) :
    ‖𝓕 (penaltyHalf h i j : E3 → ℂ) ξ‖ ≤ fourierNorm h ξ := by
  rw [fourier_penaltyHalf]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖(penaltyMult i k ξ : ℂ) * 𝓕 (h k j : E3 → ℂ) ξ‖
      ≤ ∑ k, ‖𝓕 (h k j : E3 → ℂ) ξ‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (abs_penaltyMult_le i k ξ) (norm_nonneg _)).trans
          (le_of_eq (one_mul _))
    _ ≤ fourierNorm h ξ := Finset.sum_le_sum fun k _ =>
        Finset.single_le_sum (f := fun l => ‖𝓕 (h k l : E3 → ℂ) ξ‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

theorem norm_fourier_penaltyOp_le (h : TensorField) (i j : Fin 3) (ξ : E3) :
    ‖𝓕 (penaltyOp h i j : E3 → ℂ) ξ‖ ≤ fourierNorm h ξ := by
  rw [fourier_penaltyOp, ← fourier_penaltyHalf, ← fourier_penaltyHalf, norm_mul]
  have h1 := norm_fourier_penaltyHalf_le h i j ξ
  have h2 := norm_fourier_penaltyHalf_le h j i ξ
  have h3 := norm_add_le (𝓕 (penaltyHalf h i j : E3 → ℂ) ξ) (𝓕 (penaltyHalf h j i : E3 → ℂ) ξ)
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h4]; linarith

theorem norm_fourier_augmentedOp_le {lam : ℝ} (hlam : 0 < lam) (h : TensorField) (i j : Fin 3)
    (ξ : E3) :
    ‖𝓕 (augmentedOp lam h i j) ξ‖ ≤
      ((∫ p, lineWeight2 lam p ∂paramMeasure) + 1) * fourierNorm h ξ := by
  rw [fourier_augmentedOp hlam h i j ξ, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_symbolOp_le hlam ξ _ i j)
    (norm_fourier_penaltyOp_le h i j ξ))

theorem sqrt_weight_le {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    √(lam + π ^ 2 * ‖ξ‖ ^ 2) ≤ √lam + π * ‖ξ‖ := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hlam.le
  nlinarith [mul_nonneg (Real.sqrt_nonneg lam) (mul_nonneg Real.pi_pos.le (norm_nonneg ξ))]

theorem integrable_norm_mul_fourierNorm (h : TensorField) :
    Integrable fun ξ => ‖ξ‖ * fourierNorm h ξ := by
  simp_rw [fourierNorm, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have := (𝓕 (h i j)).integrable_pow_mul volume 1
  simpa [SchwartzMap.fourier_coe] using this

/-- The squared weighted `H^{-1/2}_λ` norm `∫ ‖ĥ(ξ)‖²_F / √(λ + π² ‖ξ‖²) dξ`. -/
def hMinusHalfSq (lam : ℝ) (h : TensorField) : ℝ :=
  ∫ ξ, fourierFrob h ξ / √(lam + π ^ 2 * ‖ξ‖ ^ 2)

/-- The squared weighted `H^{1/2}_λ` norm `∫ √(λ + π² ‖ξ‖²) ∑ᵢⱼ |𝓕 gᵢⱼ (ξ)|² dξ` of a tensor
function `g` (its Fourier transform taken as the Fourier integral). -/
def hHalfSq (lam : ℝ) (g : Fin 3 → Fin 3 → E3 → ℂ) : ℝ :=
  ∫ ξ, √(lam + π ^ 2 * ‖ξ‖ ^ 2) * ∑ i, ∑ j, ‖𝓕 (g i j) ξ‖ ^ 2

theorem integrable_hHalf_augmentedOp {lam : ℝ} (hlam : 0 < lam) (h : TensorField) :
    Integrable fun ξ => √(lam + π ^ 2 * ‖ξ‖ ^ 2) *
      ∑ i, ∑ j, ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2 := by
  set K : ℝ := (∫ p, lineWeight2 lam p ∂paramMeasure) + 1
  have hK : 0 ≤ K := by
    have := integral_nonneg (f := lineWeight2 lam) (μ := paramMeasure) (lineWeight2_nonneg lam)
    positivity
  have hbound : Integrable fun ξ => (√lam * fourierNorm h ξ + π * (‖ξ‖ * fourierNorm h ξ)) *
      (9 * K ^ 2 * fourierSup h) :=
    ((((integrable_fourierNorm h).const_mul _).add
      ((integrable_norm_mul_fourierNorm h).const_mul _)).mul_const _)
  refine hbound.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · have hc : ∀ i j, Continuous fun ξ => ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2 := fun i j =>
      (continuous_fourier_augmentedOp hlam h i j).norm.pow 2
    have hs : Continuous fun ξ : E3 => √(lam + π ^ 2 * ‖ξ‖ ^ 2) := by fun_prop
    exact (hs.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      hc i j)).aestronglyMeasurable
  · have hfn := fourierNorm_nonneg h ξ
    have hfs := fourierNorm_le h ξ
    have hterm : ∀ i j, ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2 ≤
        K ^ 2 * (fourierNorm h ξ * fourierSup h) :=
      fun i j => by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_augmentedOp_le hlam h i j ξ) 2
        rw [mul_pow] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [sq]; exact mul_le_mul_of_nonneg_left hfs hfn
    have hsum : ∑ i, ∑ j, ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2 ≤
        9 * (K ^ 2 * (fourierNorm h ξ * fourierSup h)) := by
      calc ∑ i, ∑ j, ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2
          ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, K ^ 2 * (fourierNorm h ξ * fourierSup h) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = 9 * (K ^ 2 * (fourierNorm h ξ * fourierSup h)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hr := sqrt_weight_le hlam ξ
    have hs0 : 0 ≤ ∑ i, ∑ j, ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc √(lam + π ^ 2 * ‖ξ‖ ^ 2) * ∑ i, ∑ j, ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2
        ≤ (√lam + π * ‖ξ‖) * (9 * (K ^ 2 * (fourierNorm h ξ * fourierSup h))) :=
          mul_le_mul hr hsum hs0 (by positivity)
      _ = _ := by ring

/-- **BR-10b-2: `H^{-1/2} → H^{1/2}` stability of the augmented operator (squared form).** For
every `λ > 0` and every symmetric Schwartz 2-tensor field `h` on `ℝ³`,
`c(λ)² ‖h‖²_{H^{-1/2}_λ} ≤ ‖P_λ h‖²_{H^{1/2}_λ}` with `c(λ) = augConst λ`, where the `H^{1/2}`
norm is taken of the genuine Fourier transform of the `L¹` function `P_λ h`. -/
theorem augmented_op_stability_sq {lam : ℝ} (hlam : 0 < lam) {h : TensorField}
    (hh : h.IsSymm) :
    augConst lam ^ 2 * hMinusHalfSq lam h ≤ hHalfSq lam (augmentedOp lam h) := by
  unfold hMinusHalfSq hHalfSq
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => ?_)
    (integrable_hHalf_augmentedOp hlam h) (Filter.Eventually.of_forall fun ξ => ?_)
  · have : 0 ≤ fourierFrob h ξ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    positivity
  · set r := √(lam + π ^ 2 * ‖ξ‖ ^ 2)
    set F := fourierFrob h ξ
    set B := ∑ i, ∑ j, ‖𝓕 (augmentedOp lam h i j) ξ‖ ^ 2
    set c := augConst lam
    have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hc : 0 < c := augConst_pos hlam
    have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have hlow : c / r * F ≤ augForm lam h ξ := augForm_lower hlam hh ξ
    have hcs := re_sum_conj_sq_le (fourierMat h ξ) (fun i j => 𝓕 (augmentedOp lam h i j) ξ)
    rw [re_sum_conj_fourier_augmentedOp hlam hh ξ] at hcs
    have hF' : (∑ i, ∑ j, ‖fourierMat h ξ i j‖ ^ 2) = F := rfl
    rw [hF'] at hcs
    have h0 : 0 ≤ c / r * F := by positivity
    have hsq : (c / r * F) ^ 2 ≤ F * B := (pow_le_pow_left₀ h0 hlow 2).trans hcs
    have key : c ^ 2 * F ≤ r ^ 2 * B := by
      rcases hF.eq_or_lt with h' | h'
      · rw [← h']; simp only [mul_zero]; positivity
      · have : (c / r * F) ^ 2 = c ^ 2 * F / r ^ 2 * F := by field_simp
        rw [this] at hsq
        have h2 : c ^ 2 * F / r ^ 2 ≤ B := le_of_mul_le_mul_right (by linarith) h'
        rwa [div_le_iff₀ (by positivity), mul_comm B] at h2
    calc c ^ 2 * (F / r) = c ^ 2 * F / r := by ring
      _ ≤ r ^ 2 * B / r := div_le_div_of_nonneg_right key hr.le
      _ = r * B := by field_simp

/-- **BR-10b-2 headline: `c ‖h‖_{H^{-1/2}} ≤ ‖P_λ h‖_{H^{1/2}}`** for every `λ > 0` and every
symmetric Schwartz 2-tensor field `h` on `ℝ³`, with `c = augConst λ > 0`. -/
theorem augmented_op_stability {lam : ℝ} (hlam : 0 < lam) {h : TensorField} (hh : h.IsSymm) :
    augConst lam * √(hMinusHalfSq lam h) ≤ √(hHalfSq lam (augmentedOp lam h)) := by
  have h1 := Real.sqrt_le_sqrt (augmented_op_stability_sq hlam hh)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (augConst_pos hlam).le] at h1

end MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D
