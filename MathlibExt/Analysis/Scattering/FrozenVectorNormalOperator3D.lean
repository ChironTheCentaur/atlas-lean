/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-!
# The frozen vector normal operator of the Stefanov–Uhlmann gradient system is scalar

In the Stefanov–Uhlmann identity for conformal metrics the velocity block of the weight is
`P_v w = ‖v‖² w − 2 ⟪w, v⟫ v` along each ray. In a FROZEN model the direction `v = D(θ, s)` is
constant along each line `z + t D`, so the vector normal operator
`N_v w (z) = ∫ W(p) P_D (P_D w (z + t D)) dp` has the matrix weight `P_D P_D`. This file shows:

* `householder_householder`: `P_v (P_v u) = ‖v‖⁴ u` (for unit `v`, `P_v` is a Householder
  reflection), on complex vectors.
* `vecOp_eq_genOp`: so `N_v` acts COMPONENTWISE, as the scalar line-family operator `genOp` of
  `FixedLambdaAnisoCutoffScalarNormal3D` with the weight `W ‖D‖⁴`.
* `vec_quadratic_form_eq`: on gradient fields `w = ∇f`, `f` Schwartz,
  `Σᵢ ⟨∂ᵢ f, (N_v ∇f)ᵢ⟩ = ∫ σ(ξ) 4π² ‖ξ‖² ‖𝓕 f ξ‖² dξ`, with `σ` the symbol of the weight `W ‖D‖⁴`.
* `vec_form_coercive`: if `Re σ(ξ) ≥ c / √(1 + ‖ξ‖²)`, then
  `Re Σᵢ ⟨∂ᵢ f, (N_v ∇f)ᵢ⟩ ≥ c ∫ 4π² ‖ξ‖² ‖𝓕 f ξ‖² / √(1 + ‖ξ‖²)`, i.e. the vector form controls
  `‖f‖²` in a homogeneous `H^{1/2}` norm.
* `launch_vec_form_coercive` (headline, unconditional): for the launch family of
  `BasePointCutoffFrozenEllipticity3D` (bending `α₀ ≤ α ≤ α₁`, invertible frame `A`, slope cut-off
  with small tail) and the vector weight `bpWeight / ‖D‖⁴`, the bound holds with
  `c = (gaussConst α₀ / 2) / √(1 + |A|²_F)`, via `bpSymbol_re_lower`.

## Scope (read before using)

* FROZEN AND FLAT: straight lines `z + t D(θ, s)` in `ℝ³`, direction constant along each line,
  Schwartz `f` on all of `ℝ³`. No collar, no curved metric, no weight error. It is rung S3' of
  `herglotz-d1/br12c2-step2/S8_PAPER_CHECK.md` in the project files.
* The headline uses the vector weight `bpWeight / ‖D‖⁴`, chosen so that the componentwise weight
  is exactly `bpWeight`. For INJECTIVITY that is allowed: the data vanish on every line, so every
  weighted normal operator vanishes. The vector weight `bpWeight` itself (componentwise weight
  `bpWeight · ‖D‖⁴`, which grows like `s⁴` in the slope) is NOT treated: its symbol bound would
  need the tail estimate redone with that factor. `vec_form_coercive` covers it once that bound is
  known.
* The weight is free ONLY because the data vanish. A curved version (S8') may divide only by
  functions of the launch data `(z, w)`, never by functions of the point `γ(t)` on the ray.
* This is the vector-valued transform `∫ P_{γ'} w`, whose frozen normal operator is scalar because
  `P_D² = ‖D‖⁴ I`. It is NOT the 1-form transform `∫ ⟪w, γ'⟫`, whose normal operator has the weight
  `D ⊗ D` and is not scalar. It also needs `P_D` constant along each line, which is exactly what
  fails on curved rays (condition R2 of `S8_PAPER_CHECK.md`).
* The frame `A` must be invertible (so that `D` never vanishes); `c` degrades like `|A|_F^{-1}`.
* Nothing here is about lens caps or the per-pair injectivity hypothesis of BR-12c-2.

## References

No mathematical novelty is claimed.

* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332 (the weighted gradient transform for conformal metrics).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D

open MeasureTheory Real
open scoped FourierTransform SchwartzMap ComplexConjugate LineDeriv InnerProductSpace ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D

/-! ## The weight `P_v` and its square -/

/-- `P_v u = ‖v‖² u − 2 ⟪u, v⟫ v`, for a real direction `v` and a complex vector `u`. -/
def householder (v : E3) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => (‖v‖ ^ 2 : ℂ) * u i - 2 * (∑ j, u j * (v j : ℂ)) * (v i : ℂ)

theorem normSq_eq_sum (v : E3) :
    ((‖v‖ : ℝ) : ℂ) ^ 2 = (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  exact_mod_cast h

/-- **`P_v P_v = ‖v‖⁴`.** -/
theorem householder_householder (v : E3) (u : Fin 3 → ℂ) :
    householder v (householder v u) = ((‖v‖ ^ 4 : ℝ) : ℂ) • u := by
  funext i
  have hn := normSq_eq_sum v
  simp only [householder, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  push_cast
  linear_combination
    (-4 * (u 0 * (v 0 : ℂ) + u 1 * (v 1 : ℂ) + u 2 * (v 2 : ℂ)) * (v i : ℂ)) * hn

/-! ## The frozen vector normal operator -/

/-- The weight of the componentwise operator: `W(θ, s, t) ‖D(θ, s)‖⁴`. -/
def vecWeight (W : ℝ × ℝ × ℝ → ℝ) (D : ℝ → ℝ → E3) (p : ℝ × ℝ × ℝ) : ℝ :=
  W p * ‖D p.1 p.2.1‖ ^ 4

/-- The frozen vector normal operator `N_v w (z)ᵢ = ∫ W(p) (P_D P_D w(z + t D))ᵢ dp`. -/
def vecOp (W : ℝ × ℝ × ℝ → ℝ) (D : ℝ → ℝ → E3) (w : E3 → Fin 3 → ℂ) (z : E3) (i : Fin 3) : ℂ :=
  ∫ p, (W p : ℂ) * householder (D p.1 p.2.1)
    (householder (D p.1 p.2.1) (w (z + p.2.2 • D p.1 p.2.1))) i ∂paramMeasure

/-- **The frozen vector operator is scalar, componentwise**, with weight `W ‖D‖⁴`. -/
theorem vecOp_eq_genOp (W : ℝ × ℝ × ℝ → ℝ) (D : ℝ → ℝ → E3) (w : E3 → Fin 3 → ℂ) (z : E3)
    (i : Fin 3) : vecOp W D w z i = genOp (vecWeight W D) D (fun x => w x i) z := by
  unfold vecOp genOp vecWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [householder_householder, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-! ## Gradient fields -/

/-- The unit vectors of `ℝ³`. -/
abbrev unitVec (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The (complex) gradient field of `f`: `(∇f)ᵢ = ∂ᵢ f`. -/
def grad (f : 𝓢(E3, ℂ)) (x : E3) (i : Fin 3) : ℂ := fderiv ℝ f x (unitVec i)

theorem grad_eq (f : 𝓢(E3, ℂ)) (i : Fin 3) :
    (fun x => grad f x i) = ⇑(∂_{unitVec i} f : 𝓢(E3, ℂ)) := by
  funext x; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; rfl

/-- `‖𝓕 (∂_e f) ξ‖² = 4π² ⟪ξ, e⟫² ‖𝓕 f ξ‖²`. -/
theorem norm_fourier_lineDeriv_sq (f : 𝓢(E3, ℂ)) (e ξ : E3) :
    ‖𝓕 ((∂_{e} f : 𝓢(E3, ℂ)) : E3 → ℂ) ξ‖ ^ 2 =
      4 * π ^ 2 * ⟪ξ, e⟫_ℝ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun x : E3 => ⟪x, e⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, ← SchwartzMap.fourier_coe]
  rw [norm_smul, norm_smul, mul_pow, mul_pow]
  have h2 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [h2, Real.norm_eq_abs, sq_abs]; ring

theorem sum_inner_unitVec_sq (ξ : E3) : ∑ i, ⟪ξ, unitVec i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [unitVec, EuclideanSpace.inner_single_right]

/-- `Σᵢ ‖𝓕 (∂ᵢ f) ξ‖² = 4π² ‖ξ‖² ‖𝓕 f ξ‖²`. -/
theorem sum_norm_fourier_grad_sq (f : 𝓢(E3, ℂ)) (ξ : E3) :
    ∑ i, ((‖𝓕 ((∂_{unitVec i} f : 𝓢(E3, ℂ)) : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) =
      ((4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have h : ∑ i, ‖𝓕 ((∂_{unitVec i} f : 𝓢(E3, ℂ)) : E3 → ℂ) ξ‖ ^ 2 =
      4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by
    simp_rw [norm_fourier_lineDeriv_sq]
    rw [← sum_inner_unitVec_sq ξ, Finset.mul_sum, Finset.sum_mul]
  exact_mod_cast h

/-! ## Plancherel form and coercivity on gradient fields -/

section Form

variable {W : ℝ × ℝ × ℝ → ℝ} {D : ℝ → ℝ → E3}

theorem vecWeight_nonneg (hW0 : ∀ p, 0 ≤ W p) (p : ℝ × ℝ × ℝ) : 0 ≤ vecWeight W D p :=
  mul_nonneg (hW0 p) (by positivity)

theorem continuous_vecWeight (hWc : Continuous W) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) :
    Continuous (vecWeight W D) := by
  unfold vecWeight
  have : Continuous fun p : ℝ × ℝ × ℝ => D p.1 p.2.1 :=
    hDc.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
  fun_prop

/-- **Plancherel form on gradient fields:**
`Σᵢ ⟨∂ᵢ f, (N_v ∇f)ᵢ⟩ = ∫ σ(ξ) 4π² ‖ξ‖² ‖𝓕 f ξ‖² dξ`, `σ` the symbol of the weight `W ‖D‖⁴`. -/
theorem vec_quadratic_form_eq (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable (vecWeight W D) paramMeasure)
    (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) (f : 𝓢(E3, ℂ)) :
    ∑ i, ∫ z, conj (grad f z i) * vecOp W D (grad f) z i =
      ∫ ξ, genSymbol (vecWeight W D) D ξ *
        ((4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have h0 := vecWeight_nonneg (D := D) hW0
  have hc := continuous_vecWeight hWc hDc
  have hterm : ∀ i : Fin 3, ∫ z, conj (grad f z i) * vecOp W D (grad f) z i =
      ∫ ξ, genSymbol (vecWeight W D) D ξ *
        ((‖𝓕 ((∂_{unitVec i} f : 𝓢(E3, ℂ)) : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    simp_rw [vecOp_eq_genOp, grad_eq f i]
    have := gen_quadratic_form_eq h0 hc hWi hDc (∂_{unitVec i} f : 𝓢(E3, ℂ))
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [show grad f z i = (∂_{unitVec i} f : 𝓢(E3, ℂ)) z from congrFun (grad_eq f i) z]
  simp_rw [hterm]
  rw [← integral_finsetSum _ (fun i _ => integrable_genSymbol_mul h0 hc hWi hDc _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [← Finset.mul_sum, sum_norm_fourier_grad_sq]

/-- **Coercivity of the frozen vector form on gradient fields (headline).** If the symbol of the
weight `W ‖D‖⁴` is elliptic of order `-1`, then the vector form controls `f` in homogeneous
`H^{1/2}`: `c ∫ 4π² ‖ξ‖² ‖𝓕 f‖² / √(1 + ‖ξ‖²) ≤ Re Σᵢ ⟨∂ᵢ f, (N_v ∇f)ᵢ⟩`. -/
theorem vec_form_coercive (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable (vecWeight W D) paramMeasure)
    (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) {c : ℝ} (hc0 : 0 ≤ c)
    (hσ : ∀ ξ, c / √(1 + ‖ξ‖ ^ 2) ≤ (genSymbol (vecWeight W D) D ξ).re) (f : 𝓢(E3, ℂ)) :
    c * ∫ ξ, 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∑ i, ∫ z, conj (grad f z i) * vecOp W D (grad f) z i).re := by
  have h0 := vecWeight_nonneg (D := D) hW0
  have hc := continuous_vecWeight hWc hDc
  rw [vec_quadratic_form_eq hW0 hWc hWi hDc f]
  have hi : Integrable fun ξ => genSymbol (vecWeight W D) D ξ *
      ((4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h := integrable_finsetSum (Finset.univ : Finset (Fin 3))
      (fun i _ => integrable_genSymbol_mul h0 hc hWi hDc (∂_{unitVec i} f : 𝓢(E3, ℂ)))
    refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← Finset.mul_sum, sum_norm_fourier_grad_sq]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi,
    ← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity)
    (Complex.reCLM.integrable_comp hi) (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Complex.reCLM_apply, Complex.re_mul_ofReal]
  have hpos : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 := by positivity
  calc c * (4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2))
      = c / √(1 + ‖ξ‖ ^ 2) * (4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hσ ξ) hpos

end Form

/-! ## An unconditional instance: the launch family of `BasePointCutoffFrozenEllipticity3D` -/

/-- For an invertible frame the line directions never vanish. -/
theorem anisoDir_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (θ s : ℝ) :
    anisoDir A θ s ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  simp only [anisoDir, PiLp.zero_apply] at h0 h1
  change A 0 0 * Real.cos θ + A 0 1 * Real.sin θ = 0 at h0
  change A 1 0 * Real.cos θ + A 1 1 * Real.sin θ = 0 at h1
  rw [Matrix.det_fin_two] at hA
  have hc : Real.cos θ * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
    linear_combination A 1 1 * h0 - A 0 1 * h1
  have hs : Real.sin θ * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
    linear_combination A 0 0 * h1 - A 1 0 * h0
  have hc0 := (mul_eq_zero.1 hc).resolve_right hA
  have hs0 := (mul_eq_zero.1 hs).resolve_right hA
  have := Real.cos_sq_add_sin_sq θ
  rw [hc0, hs0] at this; norm_num at this

/-- The vector weight chosen so that the componentwise weight is exactly `bpWeight`:
`bpWeight / ‖D‖⁴`. For injectivity the weight of the normal operator is ours to choose, since
the data vanish on every line. -/
def launchVecWeight (α ψ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  bpWeight α ψ p / ‖anisoDir A p.1 p.2.1‖ ^ 4

theorem vecWeight_launchVecWeight {α ψ : ℝ → ℝ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det ≠ 0) : vecWeight (launchVecWeight α ψ A) (anisoDir A) = bpWeight α ψ := by
  funext p
  have : ‖anisoDir A p.1 p.2.1‖ ≠ 0 := norm_ne_zero_iff.2 (anisoDir_ne_zero hA _ _)
  unfold vecWeight launchVecWeight
  field_simp

/-- **Unconditional frozen vector coercivity for the launch family.** For every bending
`α₀ ≤ α ≤ α₁`, every invertible frame `A` and a slope cut-off with small tail, the frozen vector
normal operator with weight `bpWeight / ‖D‖⁴` satisfies, for every Schwartz `f`,
`(g/2)/√(1 + |A|²) ∫ 4π² ‖ξ‖² ‖𝓕 f‖² / √(1 + ‖ξ‖²) ≤ Re Σᵢ ⟨∂ᵢ f, (N_v ∇f)ᵢ⟩`
with `g = gaussConst α₀`. -/
theorem launch_vec_form_coercive {α₀ α₁ S M : ℝ} {α ψ : ℝ → ℝ} (hα : BendBounds α₀ α₁ α)
    (h : SlopeCutoff S M ψ) (hS : 0 ≤ S)
    (hsmall : tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)) ≤ gaussConst α₀ / 2)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (f : 𝓢(E3, ℂ)) :
    gaussConst α₀ / 2 / √(1 + frobSq A) *
        ∫ ξ, 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∑ i, ∫ z, conj (grad f z i) *
        vecOp (launchVecWeight α ψ A) (anisoDir A) (grad f) z i).re := by
  have hc := h.smooth.continuous
  have hF : 0 ≤ frobSq A := by unfold frobSq; positivity
  have hg := gaussConst_pos hα.pos
  have hD : Continuous fun q : ℝ × ℝ => anisoDir A q.1 q.2 :=
    (continuous_anisoDir A).comp (by fun_prop)
  have hW0 : ∀ p, 0 ≤ launchVecWeight α ψ A p := fun p =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (h.nonneg _)) (by positivity)
  have hWc : Continuous (launchVecWeight α ψ A) := by
    have hD' : Continuous fun p : ℝ × ℝ × ℝ => anisoDir A p.1 p.2.1 :=
      hD.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
    exact (hα.continuous_bpWeight hc).div (hD'.norm.pow 4)
      (fun p => pow_ne_zero 4 (norm_ne_zero_iff.2 (anisoDir_ne_zero hA _ _)))
  have hWi : Integrable (vecWeight (launchVecWeight α ψ A) (anisoDir A)) paramMeasure := by
    rw [vecWeight_launchVecWeight hA]; exact hα.integrable_bpWeight hc h.nonneg h.le_one
  refine vec_form_coercive hW0 hWc hWi hD (by positivity) (fun ξ => ?_) f
  rw [vecWeight_launchVecWeight hA]
  have h1 := hα.bpSymbol_re_lower h hS hsmall A ξ
  have h2 : gaussConst α₀ / 2 / (√(1 + frobSq A) * √(1 + ‖ξ‖ ^ 2)) ≤
      gaussConst α₀ / 2 / √(freqSq A ξ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (freqSq_pos A ξ))
      (Real.sqrt_le_sqrt (freqSq_le A ξ))
  rw [div_div]
  exact h2.trans h1

/-- **The hypotheses are satisfiable.** For all bendings `α₀ ≤ α ≤ α₁` and all large radii `S`
there is ONE `C_c^∞` launch cut-off `ψ` for which the frozen vector bound holds for every
invertible frame `A` and every Schwartz `f`. -/
theorem exists_launch_cutoff_vec_coercive {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ ≤ α₁) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) ∧
      (∀ l, |l| ≤ S → ψ l = 1) ∧ (∀ l, 2 * S ≤ |l| → ψ l = 0) ∧
      ∀ α : ℝ → ℝ, BendBounds α₀ α₁ α → ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), A.det ≠ 0 →
        ∀ f : 𝓢(E3, ℂ), gaussConst α₀ / 2 / √(1 + frobSq A) *
          ∫ ξ, 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
            (∑ i, ∫ z, conj (grad f z i) *
              vecOp (launchVecWeight α ψ A) (anisoDir A) (grad f) z i).re := by
  have hα₁ : 0 < α₁ := hα₀.trans_le h01
  obtain ⟨M, hM⟩ := exists_slopeCutoff
  have hlim : Filter.Tendsto (fun S => tailConst α₀ α₁ S M * decayConst (1 / (4 * α₁)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun S : ℝ => S ^ 2 / (8 * α₁)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (tailPoly α₁ M * √(π / (α₀ / 8)))
    simpa [tailConst, Function.comp_def] using h2.mul_const (decayConst (1 / (4 * α₁)))
  have hev := (hlim.eventually (ge_mem_nhds (half_pos (gaussConst_pos hα₀)))).and
    (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨hsmall, hS1⟩ := hS₀ S hS
  obtain ⟨ψ, hψ, hs, h0⟩ := hM S hS1
  exact ⟨ψ, hs, fun l => ⟨hψ.nonneg l, hψ.le_one l⟩, hψ.eq_one, h0, fun α hα A hA f =>
    launch_vec_form_coercive hα hψ (by linarith) hsmall hA f⟩

end MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D
