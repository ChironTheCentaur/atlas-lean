/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-!
# Frozen Curved 3D Scattering Symmetric 2-Tensor Normal Operator (`BR-T3-SCAT-2`)

This module bridges the pointwise Fourier principal symbol coercivity of
`ScatteringTensorSymbol3D` (`BR-T3-SCAT-1`, PR `#1669`) to the concrete physical-space
exponentially-weighted frozen curved parabolic symmetric 2-tensor X-ray transform `I_F` and
curved scattering divergence operator `div_F^{curv}` on `ℝ³`.

## Mathematical setup

Fix exponential weight `F > 0` and anisotropic strictly convex quadratic bend parameters
`(a₁, a₂, b)` satisfying `0 < κ_min ≤ κ(θ) ≤ κ_max`, where
`κ(θ) = a₁ cos²θ + 2 b cos θ sin θ + a₂ sin²θ`.
Along each parabolic ray
`γ(x, λ, θ; s) = (x₀ + λ s + κ(θ) s², x₁ + s cos θ, x₂ + s sin θ)`
with tangent `γ'(s) = (λ + 2 κ(θ) s, cos θ, sin θ)`, define the exponentially-weighted frozen
tensor X-ray transform of `u : Fin 6 → ℝ³ → ℂ` (in the orthonormal `Sym²(ℝ³)` basis
`(u₀₀, u₁₁, u₂₂, √2 u₀₁, √2 u₀₂, √2 u₁₂)`):
```
(I_F u)(x; λ, θ) = ∫_ℝ exp(-F (λ s + κ(θ) s²)) ⟨u(γ(x, λ, θ; s)), γ'(s) ⊗ γ'(s)⟩ ds.
```
Its exact physical-space gauge kernel is the curved scattering symmetric gradient `d_F^{curv}`
(including the curvature coupling `(2 a₁, 2 a₂, 2 √2 b) v₀`), and the `L²`-adjoint is the curved
scattering solenoidal divergence `div_F^{curv} = (d_F^{curv})^*`.

## Main results

* `integral_parabolicGauss_zero`, `integral_parabolicGauss_one`, `integral_parabolicGauss_two`:
  exact complex Gaussian square-completion and 1D integration-by-parts moments (`k = 0, 1, 2`),
  showing that the `λ`-dependent vector multiplier factors identically as
  `parabolicGaussFactor F κ ξ q λ * rayVec F a₁ a₂ b ξ e₁ e₂ θ`.
* `norm_sq_parabolicGaussFactor`: exact squared-modulus identity
  `‖I₀(λ)‖² = (π / (κ ‖z‖)) exp(-F q² / (2 κ ‖z‖²)) exp(+F λ² / (2 κ))`,
  so ANY nontrivial compactly supported slope cutoff `χ` produces an exact lower bound with ZERO
  Gaussian perturbation error (`exp(+F λ² / (2 κ)) ≥ 1` everywhere).
* `frozenTensorXRay_dScatCurvedOp_eq_zero`: physical-space gauge invariance `I_F (d_F^{curv} v) = 0`
  for every `v : Fin 3 → 𝓢(E3, ℂ)` (confirming the solenoidal penalty cannot be dropped).
* `fourier_frozenTensorXRay` and `fourier_divScatCurvedOp`: exact Fourier multiplier identities
  linking physical-space `I_F` and `div_F^{curv}` to `ScatteringTensorSymbol3D.rayEval` and
  `ScatteringTensorSymbol3D.divScatCurved`.
* `frozenNormalForm_eq_scatWeighted`: exact Plancherel factorization identity
  `frozenNormalForm F a₁ a₂ b χ u = ∫ ν, scatNormalQuadWeighted ... (scatChiWeight F S χ) (𝓕 u ν)`
  for any continuous `χ` supported in `[-S, S]` (giving both exact lower and upper symbol bounds).
* `frozen_tensor_xray_half_sobolev_coercive`: global physical-space `H^{-1/2}_F` coercivity
  `c ‖u‖²_{H^{-1/2}_F} ≤ ‖χ I_F u‖²_{L²} + ‖div_F^{curv} u‖²_{H^{-3/2}_F}` for all
  `u : Fin 6 → 𝓢(E3, ℂ)`, uniform over all general anisotropic bends with `κ_min ≤ κ ≤ κ_max`.
* `frozen_tensor_xray_solenoidal_injective`: physical-space solenoidal injectivity of `I_F` from
  ANY arbitrarily small slope aperture `|λ| ≤ ε`.
* `frozen_normalGauge_injective`: companion normal-gauge (`u₀ = u₃ = u₄ = 0`, zero solenoidal
  penalty) physical-space injectivity from any slope aperture `|λ| ≤ ε`.

## Honest scope

This module treats the frozen constant-bend parabolic model on `ℝ³` (step `SCAT-2` of the
stripped-down Tier 3 curved 3D symmetric 2-tensor boundary rigidity roadmap). The frozen normal
form `frozenNormalForm` integrates against the flat Euclidean measure `dx dθ dλ` with no
chart-dependent Jacobian factor; matching the geometric chart normalization, variable-coefficient
geodesic freezing errors (`SCAT-4`), the nested Dirichlet collar solenoidal projection (`SCAT-3`,
SUV 2018 Lemma 4.13), and curved shell layer stripping (`SCAT-5`–`SCAT-6`) are subsequent rungs.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Inverting the local geodesic X-ray transform on tensors*,
  J. Anal. Math. 136 (2018), 151–208.
* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
* P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math. Soc.
  29 (2016), 299–332.
* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83–120.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D

open MeasureTheory Filter Topology Real Complex SchwartzMap
open scoped FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D

/-- Three-dimensional Euclidean space `ℝ³` with standard inner product. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ## Shared Helpers -/

private lemma integrable_sum {α β γ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup γ] (s : Finset β) (f : β → α → γ)
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun x => ∑ b ∈ s, f b x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero α γ μ
  | insert a t ha ih =>
      have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
      have h2 : Integrable (fun x => ∑ b ∈ t, f b x) μ :=
        ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      exact (h1.add h2).congr (.of_forall fun x => by simp [Pi.add_apply, Finset.sum_insert ha])

private lemma integral_sum {α β γ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup γ] [NormedSpace ℝ γ] (s : Finset β) (f : β → α → γ)
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ x, ∑ b ∈ s, f b x ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
      have h2 : Integrable (fun x => ∑ b ∈ t, f b x) μ :=
        integrable_sum t f fun b hb => hf b (Finset.mem_insert_of_mem hb)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add h1 h2, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma continuous_sum {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid γ]
    [TopologicalSpace γ] [ContinuousAdd γ] (s : Finset β) (f : β → α → γ)
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x => ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | insert a t ha ih =>
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
      have h2 : Continuous (fun x => ∑ b ∈ t, f b x) :=
        ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
      exact (h1.add h2).congr fun x => by simp [Pi.add_apply, Finset.sum_insert ha]

private lemma sq_sum6_le (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) ^ 2 ≤ 6 * ∑ i : Fin 6, f i ^ 2 := by
  simp only [Fin.sum_univ_six]
  nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 0 - f 2), sq_nonneg (f 0 - f 3),
    sq_nonneg (f 0 - f 4), sq_nonneg (f 0 - f 5), sq_nonneg (f 1 - f 2),
    sq_nonneg (f 1 - f 3), sq_nonneg (f 1 - f 4), sq_nonneg (f 1 - f 5),
    sq_nonneg (f 2 - f 3), sq_nonneg (f 2 - f 4), sq_nonneg (f 2 - f 5),
    sq_nonneg (f 3 - f 4), sq_nonneg (f 3 - f 5), sq_nonneg (f 4 - f 5)]

private lemma norm_single_E3 (k : Fin 3) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  fin_cases k <;> (rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [EuclideanSpace.single])

private lemma zParam_eq_sub (F ξ : ℝ) : zParam F ξ = (F : ℂ) - (ξ : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [zParam]

private lemma continuous_zParam_comp {α : Type*} [TopologicalSpace α] (F : ℝ)
    {g : α → ℝ} (hg : Continuous g) :
    Continuous (fun x => zParam F (g x)) := by
  simp_rw [zParam_eq_sub]
  fun_prop

private lemma continuous_rayEval_comp {α : Type*} [TopologicalSpace α]
    {F : ℝ} (a₁ a₂ b : ℝ) (hF : 0 < F)
    {ξ e₁ e₂ θ : α → ℝ} (hξ : Continuous ξ) (he1 : Continuous e₁)
    (he2 : Continuous e₂) (hθ : Continuous θ)
    {U : Fin 6 → α → ℂ} (hU : ∀ i : Fin 6, Continuous (U i)) :
    Continuous (fun x => rayEval F a₁ a₂ b (ξ x) (e₁ x) (e₂ x) (θ x) (fun i => U i x)) := by
  have hz : Continuous (fun x => zParam F (ξ x)) := continuous_zParam_comp F hξ
  have hz_ne : ∀ x, zParam F (ξ x) ≠ 0 := fun x => zParam_ne_zero hF (ξ x)
  have hinv : Continuous (fun x => (zParam F (ξ x))⁻¹) := hz.inv₀ hz_ne
  have hq : Continuous (fun x => ((e₁ x * Real.cos (θ x) + e₂ x * Real.sin (θ x) : ℝ) : ℂ)) := by
    fun_prop
  have hκ : Continuous (fun x =>
      ((bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) : ℝ) : ℂ)) := by
    unfold bendForm; fun_prop
  have hc0 : Continuous (fun x =>
      Complex.I * ((e₁ x * Real.cos (θ x) + e₂ x * Real.sin (θ x) : ℝ) : ℂ) /
        zParam F (ξ x)) := by
    simp_rw [div_eq_mul_inv]
    exact (continuous_const.mul hq).mul hinv
  have hc00 : Continuous (fun x =>
      -(((e₁ x * Real.cos (θ x) + e₂ x * Real.sin (θ x) : ℝ) : ℂ) / zParam F (ξ x)) ^ 2 +
        2 * ((bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) : ℝ) : ℂ) /
          zParam F (ξ x)) := by
    simp_rw [div_eq_mul_inv]
    exact ((hq.mul hinv).pow 2).neg.add ((continuous_const.mul hκ).mul hinv)
  have ht0 : Continuous (fun x =>
      (-(((e₁ x * Real.cos (θ x) + e₂ x * Real.sin (θ x) : ℝ) : ℂ) / zParam F (ξ x)) ^ 2 +
        2 * ((bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) : ℝ) : ℂ) /
          zParam F (ξ x)) * U 0 x) := hc00.mul (hU 0)
  have ht1 : Continuous (fun x => ((Real.cos (θ x) ^ 2 : ℝ) : ℂ) * U 1 x) :=
    (by fun_prop : Continuous fun x => ((Real.cos (θ x) ^ 2 : ℝ) : ℂ)).mul (hU 1)
  have ht2 : Continuous (fun x => ((Real.sin (θ x) ^ 2 : ℝ) : ℂ) * U 2 x) :=
    (by fun_prop : Continuous fun x => ((Real.sin (θ x) ^ 2 : ℝ) : ℂ)).mul (hU 2)
  have ht3 : Continuous (fun x =>
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos (θ x) : ℂ) *
        (Complex.I * ((e₁ x * Real.cos (θ x) + e₂ x * Real.sin (θ x) : ℝ) : ℂ) /
          zParam F (ξ x))) * U 3 x) :=
    (continuous_const.mul ((by fun_prop : Continuous fun x => (Real.cos (θ x) : ℂ)).mul hc0)).mul
      (hU 3)
  have ht4 : Continuous (fun x =>
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin (θ x) : ℂ) *
        (Complex.I * ((e₁ x * Real.cos (θ x) + e₂ x * Real.sin (θ x) : ℝ) : ℂ) /
          zParam F (ξ x))) * U 4 x) :=
    (continuous_const.mul ((by fun_prop : Continuous fun x => (Real.sin (θ x) : ℂ)).mul hc0)).mul
      (hU 4)
  have ht5 : Continuous (fun x =>
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos (θ x) * Real.sin (θ x) : ℝ) : ℂ) * U 5 x) :=
    (by fun_prop : Continuous fun x =>
      ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos (θ x) * Real.sin (θ x) : ℝ) : ℂ)).mul (hU 5)
  have hall := ((((ht0.add ht1).add ht2).add ht3).add ht4).add ht5
  refine hall.congr fun x => ?_
  unfold rayEval rayVec
  rfl

private lemma continuous_scatNormalIntegrand_comp {α : Type*} [TopologicalSpace α]
    {F κ_min a₁ a₂ b : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {ν : α → E3} (hν : Continuous ν) {θ : α → ℝ} (hθ : Continuous θ)
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    Continuous (fun x =>
      (1 / ‖zParam F (2 * Real.pi * ν x 0)‖) *
        Real.exp (-(F * (2 * Real.pi * ν x 1 * Real.cos (θ x) +
            2 * Real.pi * ν x 2 * Real.sin (θ x)) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) *
            ‖zParam F (2 * Real.pi * ν x 0)‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b (2 * Real.pi * ν x 0) (2 * Real.pi * ν x 1) (2 * Real.pi * ν x 2)
          (θ x) (fun i => 𝓕 (u i : E3 → ℂ) (ν x))‖ ^ 2) := by
  have hν0 : Continuous (fun x => 2 * Real.pi * ν x 0) :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp hν)
  have hν1 : Continuous (fun x => 2 * Real.pi * ν x 1) :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp hν)
  have hν2 : Continuous (fun x => 2 * Real.pi * ν x 2) :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ 2).comp hν)
  have hz : Continuous (fun x => zParam F (2 * Real.pi * ν x 0)) :=
    continuous_zParam_comp F hν0
  have hU : ∀ i : Fin 6, Continuous (fun x => 𝓕 (u i : E3 → ℂ) (ν x)) := fun i =>
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (u i).integrable).comp hν
  have hr := continuous_rayEval_comp a₁ a₂ b hF hν0 hν1 hν2 hθ hU
  have hκ_c : Continuous (fun x => bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x))) := by
    unfold bendForm; fun_prop
  have hnum : Continuous (fun x =>
      -(F * (2 * Real.pi * ν x 1 * Real.cos (θ x) +
        2 * Real.pi * ν x 2 * Real.sin (θ x)) ^ 2)) :=
    (continuous_const.mul (((hν1.mul (Real.continuous_cos.comp hθ)).add
      (hν2.mul (Real.continuous_sin.comp hθ))).pow 2)).neg
  have hden : Continuous (fun x =>
      2 * bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) *
        ‖zParam F (2 * Real.pi * ν x 0)‖ ^ 2) :=
    (continuous_const.mul hκ_c).mul (hz.norm.pow 2)
  have hden_ne : ∀ x,
      2 * bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) *
        ‖zParam F (2 * Real.pi * ν x 0)‖ ^ 2 ≠ 0 := fun x => by
    have := lt_of_lt_of_le hκmin (hbend (θ x))
    have := norm_zParam_pos hF (2 * Real.pi * ν x 0)
    positivity
  exact ((continuous_const.div hz.norm fun x => (norm_zParam_pos hF _).ne').mul
    (Real.continuous_exp.comp (hnum.div hden hden_ne))).mul (hr.norm.pow 2)

private lemma continuous_planchIntegrand_comp {α : Type*} [TopologicalSpace α]
    {F κ_min a₁ a₂ b : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {lam : α → ℝ} (hlam : Continuous lam)
    {ν : α → E3} (hν : Continuous ν) {θ : α → ℝ} (hθ : Continuous θ)
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    Continuous (fun x =>
      (Real.pi / (bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) *
          ‖zParam F (2 * Real.pi * ν x 0)‖)) *
        Real.exp (-(F * (2 * Real.pi * ν x 1 * Real.cos (θ x) +
            2 * Real.pi * ν x 2 * Real.sin (θ x)) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) *
            ‖zParam F (2 * Real.pi * ν x 0)‖ ^ 2)) *
        Real.exp (F * lam x ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)))) *
        ‖rayEval F a₁ a₂ b (2 * Real.pi * ν x 0) (2 * Real.pi * ν x 1) (2 * Real.pi * ν x 2)
          (θ x) (fun i => 𝓕 (u i : E3 → ℂ) (ν x))‖ ^ 2) := by
  have hbase := continuous_scatNormalIntegrand_comp hF hκmin hbend hν hθ u
  have hκ_c : Continuous (fun x => bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x))) := by
    unfold bendForm; fun_prop
  have hκ_ne : ∀ x, bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x)) ≠ 0 :=
    fun x => (lt_of_lt_of_le hκmin (hbend (θ x))).ne'
  have hfac : Continuous (fun x =>
      (Real.pi / bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x))) *
        Real.exp (F * lam x ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos (θ x)) (Real.sin (θ x))))) :=
    (continuous_const.div hκ_c hκ_ne).mul
      (Real.continuous_exp.comp ((continuous_const.mul (hlam.pow 2)).div
        (continuous_const.mul hκ_c) fun x => mul_ne_zero two_ne_zero (hκ_ne x)))
  have hprod := hfac.mul hbase
  refine hprod.congr fun x => ?_
  dsimp only [Pi.mul_apply]
  ring

/-! ## Section 1: Exact Parabolic Complex Gaussian Moment Identities (`k = 0, 1, 2`) -/

/-- Exact scalar complex Gaussian factor
`I₀(F, κ, ξ, q, λ) = (π / (z κ))^{1/2} exp((i q - z λ)² / (4 z κ))`
arising from completing the square in the frozen parabolic ray integral. -/
def parabolicGaussFactor (F κ ξ q lam : ℝ) : ℂ :=
  let z : ℂ := zParam F ξ
  ((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
    Complex.exp ((Complex.I * (q : ℂ) - z * (lam : ℂ)) ^ 2 / (4 * z * (κ : ℂ)))

/-- The complex exponential integrand `exp(-z (λ s + κ s²) + i q s)`. -/
def parabolicGaussKernel (F κ ξ q lam s : ℝ) : ℂ :=
  Complex.exp
    (-zParam F ξ * (((lam * s + κ * s ^ 2 : ℝ) : ℂ)) + Complex.I * ((q * s : ℝ) : ℂ))

private lemma neg_zParam_mul_re {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ) (ξ : ℝ) :
    (-zParam F ξ * (κ : ℂ)).re < 0 := by
  have : (-zParam F ξ * (κ : ℂ)).re = -(F * κ) := by
    simp [zParam, Complex.mul_re]
  rw [this]
  nlinarith

private lemma norm_parabolicGaussKernel (F κ ξ q lam s : ℝ) :
    ‖parabolicGaussKernel F κ ξ q lam s‖ = Real.exp (-F * (lam * s + κ * s ^ 2)) := by
  unfold parabolicGaussKernel
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zParam]
  ring

private lemma parabolicGaussKernel_eq_quad (F κ ξ q lam s : ℝ) :
    parabolicGaussKernel F κ ξ q lam s =
      Complex.exp
        ((-zParam F ξ * (κ : ℂ)) * (s : ℂ) ^ 2 +
          (Complex.I * (q : ℂ) - zParam F ξ * (lam : ℂ)) * (s : ℂ) + 0) := by
  unfold parabolicGaussKernel
  congr 1
  push_cast
  ring

/-- **Exact squared modulus of `parabolicGaussFactor`**:
`‖I₀(λ)‖² = (π / (κ ‖z‖)) exp(-F q² / (2 κ ‖z‖²)) exp(+F λ² / (2 κ))`. -/
theorem norm_sq_parabolicGaussFactor {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ) (ξ q lam : ℝ) :
    ‖parabolicGaussFactor F κ ξ q lam‖ ^ 2 =
      (Real.pi / (κ * ‖zParam F ξ‖)) *
        Real.exp (-(F * q ^ 2) / (2 * κ * ‖zParam F ξ‖ ^ 2)) *
        Real.exp (F * lam ^ 2 / (2 * κ)) := by
  unfold parabolicGaussFactor
  set z : ℂ := zParam F ξ
  have hz : z ≠ 0 := zParam_ne_zero hF ξ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hw : (Real.pi : ℂ) / (z * (κ : ℂ)) ≠ 0 := div_ne_zero hpi (mul_ne_zero hz hκc)
  have hcpow_sq :
      ‖((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ)‖ ^ 2 =
        Real.pi / (κ * ‖z‖) := by
    have hmul :
        ((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
          ((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) =
        (Real.pi : ℂ) / (z * (κ : ℂ)) := by
      rw [← Complex.cpow_add _ _ hw]
      norm_num
    calc ‖((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ)‖ ^ 2
        = ‖((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ) *
            ((Real.pi : ℂ) / (z * (κ : ℂ))) ^ (1 / 2 : ℂ)‖ := by
          rw [sq, ← norm_mul]
      _ = ‖(Real.pi : ℂ) / (z * (κ : ℂ))‖ := by rw [hmul]
      _ = Real.pi / (‖z‖ * κ) := by
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hκ.le]
      _ = Real.pi / (κ * ‖z‖) := by ring
  have hexp_re :
      (((Complex.I * (q : ℂ) - z * (lam : ℂ)) ^ 2 / (4 * z * (κ : ℂ))).re) =
        -(F * q ^ 2) / (4 * κ * ‖z‖ ^ 2) + F * lam ^ 2 / (4 * κ) := by
    have hzn2 : ‖z‖ ^ 2 = F ^ 2 + ξ ^ 2 := norm_sq_zParam F ξ
    have hzn2p : 0 < ‖z‖ ^ 2 := by rw [hzn2]; positivity
    have hmulz : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
      simpa [Complex.ofReal_pow] using zParam_mul_conj F ξ
    have hzn_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_zParam_pos hF ξ).ne'
    have hsplit :
        (Complex.I * (q : ℂ) - z * (lam : ℂ)) ^ 2 / (4 * z * (κ : ℂ)) =
          starRingEnd ℂ z * ((-(q ^ 2) / (4 * κ * ‖z‖ ^ 2) : ℝ) : ℂ) -
            Complex.I * ((q * lam / (2 * κ) : ℝ) : ℂ) +
            z * ((lam ^ 2 / (4 * κ) : ℝ) : ℂ) := by
      have ht1 : (Complex.I * (q : ℂ)) ^ 2 / (4 * z * (κ : ℂ)) =
          starRingEnd ℂ z * ((-(q ^ 2) / (4 * κ * ‖z‖ ^ 2) : ℝ) : ℂ) := by
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        rw [mul_pow, hI]
        field_simp [hz, hκc, hzn_ne]
        linear_combination (q : ℂ) ^ 2 * hmulz
      have ht2 : -(2 * (Complex.I * (q : ℂ)) * (z * (lam : ℂ))) / (4 * z * (κ : ℂ)) =
          -(Complex.I * ((q * lam / (2 * κ) : ℝ) : ℂ)) := by
        push_cast; field_simp [hz, hκc]; ring
      have ht3 : (z * (lam : ℂ)) ^ 2 / (4 * z * (κ : ℂ)) =
          z * ((lam ^ 2 / (4 * κ) : ℝ) : ℂ) := by
        push_cast; field_simp [hz, hκc]
      calc (Complex.I * (q : ℂ) - z * (lam : ℂ)) ^ 2 / (4 * z * (κ : ℂ))
          = (Complex.I * (q : ℂ)) ^ 2 / (4 * z * (κ : ℂ)) +
              -(2 * (Complex.I * (q : ℂ)) * (z * (lam : ℂ))) / (4 * z * (κ : ℂ)) +
              (z * (lam : ℂ)) ^ 2 / (4 * z * (κ : ℂ)) := by ring
        _ = _ := by rw [ht1, ht2, ht3]; ring
    rw [hsplit]
    have h1 : (starRingEnd ℂ z * ((-(q ^ 2) / (4 * κ * ‖z‖ ^ 2) : ℝ) : ℂ)).re =
        -(F * q ^ 2) / (4 * κ * ‖z‖ ^ 2) := by
      rw [Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, z, zParam,
        Complex.conj_re]
      ring
    have h2 : (Complex.I * ((q * lam / (2 * κ) : ℝ) : ℂ)).re = 0 := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    have h3 : (z * ((lam ^ 2 / (4 * κ) : ℝ) : ℂ)).re = F * lam ^ 2 / (4 * κ) := by
      rw [Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, z, zParam]
      ring
    rw [Complex.add_re, Complex.sub_re, h1, h2, h3, sub_zero]
  rw [norm_mul, mul_pow, hcpow_sq, Complex.norm_exp, ← Real.exp_nat_mul, hexp_re]
  have h2 : (2 : ℕ) * (-(F * q ^ 2) / (4 * κ * ‖z‖ ^ 2) + F * lam ^ 2 / (4 * κ)) =
      -(F * q ^ 2) / (2 * κ * ‖z‖ ^ 2) + F * lam ^ 2 / (2 * κ) := by
    push_cast; ring
  rw [h2, Real.exp_add, ← mul_assoc]

/-- `k = 0` exact parabolic Gaussian integral. -/
theorem integral_parabolicGauss_zero {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ) (ξ q lam : ℝ) :
    ∫ s : ℝ, parabolicGaussKernel F κ ξ q lam s = parabolicGaussFactor F κ ξ q lam := by
  simp_rw [parabolicGaussKernel_eq_quad]
  rw [integral_cexp_quadratic (neg_zParam_mul_re hF hκ ξ)
    (Complex.I * (q : ℂ) - zParam F ξ * (lam : ℂ)) 0]
  unfold parabolicGaussFactor
  congr 1
  · congr 1; ring
  · congr 1; ring

private lemma integrable_abs_pow_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-b * t ^ 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : Integrable (fun t : ℝ => ‖t ^ (k : ℝ) * Real.exp (-b * t ^ 2)‖) :=
    (integrable_rpow_mul_exp_neg_mul_sq hb hk).norm
  have hneg : Integrable (fun t : ℝ => ‖(-t) ^ (k : ℝ) * Real.exp (-b * (-t) ^ 2)‖) :=
    hpos.comp_neg
  refine (hpos.add hneg).mono' (by fun_prop) (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases ht : 0 ≤ t
  · have h1 : |t| ^ k * Real.exp (-b * t ^ 2) = ‖t ^ (k : ℝ) * Real.exp (-b * t ^ 2)‖ := by
      rw [abs_of_nonneg ht, norm_mul, Real.rpow_natCast,
        Real.norm_of_nonneg (pow_nonneg ht k), Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h1]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · push Not at ht
    have h2 : |t| ^ k * Real.exp (-b * t ^ 2) =
        ‖(-t) ^ (k : ℝ) * Real.exp (-b * (-t) ^ 2)‖ := by
      rw [abs_of_neg ht, norm_mul, Real.rpow_natCast, neg_sq,
        Real.norm_of_nonneg (pow_nonneg (by linarith) k), Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [h2]
    exact le_add_of_nonneg_left (norm_nonneg _)

private lemma integrable_poly_parabolicGauss {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ)
    (ξ q lam : ℝ) (n : ℕ) :
    Integrable (fun s : ℝ => (s : ℂ) ^ n * parabolicGaussKernel F κ ξ q lam s) := by
  have hFc : 0 < F * κ := mul_pos hF hκ
  have hnorm : ∀ s : ℝ, ‖(s : ℂ) ^ n * parabolicGaussKernel F κ ξ q lam s‖ =
      |s| ^ n * Real.exp (F * lam ^ 2 / (4 * κ)) *
        Real.exp (-(F * κ) * (s + lam / (2 * κ)) ^ 2) := by
    intro s
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
    have hex : -F * (lam * s + κ * s ^ 2) =
        F * lam ^ 2 / (4 * κ) + -(F * κ) * (s + lam / (2 * κ)) ^ 2 := by
      field_simp [hκ.ne']; ring
    rw [hex, Real.exp_add]
    ring
  have hbase : Integrable (fun t : ℝ =>
      (|t - lam / (2 * κ)| ^ n * Real.exp (F * lam ^ 2 / (4 * κ))) *
        Real.exp (-(F * κ) * t ^ 2)) := by
    have hpoly : Integrable (fun t : ℝ =>
        ((|t| + |lam / (2 * κ)|) ^ n * Real.exp (F * lam ^ 2 / (4 * κ))) *
          Real.exp (-(F * κ) * t ^ 2)) := by
      have hexp : (fun t : ℝ => (|t| + |lam / (2 * κ)|) ^ n * Real.exp (-(F * κ) * t ^ 2)) =
          fun t => ∑ k ∈ Finset.range (n + 1),
            ((|lam / (2 * κ)| ^ (n - k) * (n.choose k : ℝ)) *
              (|t| ^ k * Real.exp (-(F * κ) * t ^ 2))) := by
        funext t
        rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hsum : Integrable (fun t : ℝ =>
          (|t| + |lam / (2 * κ)|) ^ n * Real.exp (-(F * κ) * t ^ 2)) := by
        rw [hexp]
        exact integrable_sum _ _ fun k _ => (integrable_abs_pow_exp_neg_mul_sq hFc k).const_mul _
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        hsum.const_mul (Real.exp (F * lam ^ 2 / (4 * κ)))
    refine hpoly.mono' (by fun_prop) (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : |t - lam / (2 * κ)| ≤ |t| + |lam / (2 * κ)| := abs_sub t (lam / (2 * κ))
    have hpowle : |t - lam / (2 * κ)| ^ n ≤ (|t| + |lam / (2 * κ)|) ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) htri n
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpowle (Real.exp_pos _).le) (Real.exp_pos _).le
  have hshift : Integrable (fun s : ℝ =>
      |s| ^ n * Real.exp (F * lam ^ 2 / (4 * κ)) *
        Real.exp (-(F * κ) * (s + lam / (2 * κ)) ^ 2)) := by
    have h := hbase.comp_add_right (lam / (2 * κ))
    refine h.congr (.of_forall fun s => ?_)
    simp [add_sub_cancel_right]
  refine hshift.mono' (by unfold parabolicGaussKernel; fun_prop) (.of_forall fun s => ?_)
  rw [hnorm s]

private lemma tendsto_poly_parabolicGauss_zero {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ)
    (ξ q lam : ℝ) (n : ℕ) :
    Tendsto (fun s : ℝ => (s : ℂ) ^ n * parabolicGaussKernel F κ ξ q lam s) atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ => (s : ℂ) ^ n * parabolicGaussKernel F κ ξ q lam s) atBot (𝓝 0) := by
  have hFc : 0 < F * κ := mul_pos hF hκ
  have haux : ∀ (l : Filter ℝ), Tendsto (fun s : ℝ => |s|) l atTop →
      Tendsto (fun s : ℝ => (s : ℂ) ^ n * parabolicGaussKernel F κ ξ q lam s) l (𝓝 0) := by
    intro l hl
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun s : ℝ =>
        Real.exp (F * lam ^ 2 / (4 * κ)) *
          (|s| ^ n * Real.exp (-(F * κ) * (s + lam / (2 * κ)) ^ 2))) l (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => |s| ^ n * Real.exp (-(F * κ) * (s + lam / (2 * κ)) ^ 2))
          l (𝓝 0) := by
        have hdom : ∀ᶠ s in l,
            0 ≤ |s| ^ n * Real.exp (-(F * κ) * (s + lam / (2 * κ)) ^ 2) ∧
            |s| ^ n * Real.exp (-(F * κ) * (s + lam / (2 * κ)) ^ 2) ≤
              |s| ^ n * Real.exp (-(F * κ / 4) * |s| ^ 2) := by
          filter_upwards [hl.eventually (Filter.eventually_ge_atTop (2 * |lam / (2 * κ)|))]
            with s hs
          refine ⟨by positivity, mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)⟩
          have hlo : |s| / 2 ≤ |s + lam / (2 * κ)| := by
            have := abs_sub_abs_le_abs_add s (lam / (2 * κ))
            linarith
          have hsq : |s| ^ 2 / 4 ≤ (s + lam / (2 * κ)) ^ 2 := by
            have h2 := pow_le_pow_left₀ (by positivity) hlo 2
            rw [sq_abs] at h2
            linarith
          nlinarith
        have hsmall : Tendsto (fun y : ℝ => y ^ n * Real.exp (-(F * κ / 4) * y ^ 2))
            atTop (𝓝 0) := by
          have hc : 0 < F * κ / 4 := by positivity
          have h2 : Tendsto (fun y : ℝ => (y ^ 2) ^ n * Real.exp (-(F * κ / 4) * y ^ 2))
              atTop (𝓝 0) := by
            have h3 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
              (tendsto_const_mul_atTop_of_pos hc |>.mpr
                (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
            have h4 : (fun y : ℝ => (y ^ 2) ^ n * Real.exp (-(F * κ / 4) * y ^ 2)) =
                fun y => ((F * κ / 4) ^ n)⁻¹ *
                  (((F * κ / 4) * y ^ 2) ^ n * Real.exp (-((F * κ / 4) * y ^ 2))) := by
              funext y
              rw [mul_pow, ← mul_assoc, ← mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero n hc.ne'), one_mul, neg_mul]
            rw [h4]
            simpa using h3.const_mul (((F * κ / 4) ^ n)⁻¹)
          refine squeeze_zero' (by
            filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
            exact mul_nonneg (pow_nonneg hy n) (Real.exp_pos _).le) ?_ h2
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
          have hy2 : y ≤ y ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hy2 n)
            (Real.exp_pos _).le
        exact squeeze_zero' (hdom.mono fun _ h => h.1) (hdom.mono fun _ h => h.2)
          (hsmall.comp hl)
      simpa using h1.const_mul (Real.exp (F * lam ^ 2 / (4 * κ)))
    refine hlim.congr fun s => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
    have hex : -F * (lam * s + κ * s ^ 2) =
        F * lam ^ 2 / (4 * κ) + -(F * κ) * (s + lam / (2 * κ)) ^ 2 := by
      field_simp [hκ.ne']; ring
    rw [hex, Real.exp_add]
    ring
  exact ⟨haux atTop (tendsto_abs_atTop_atTop), haux atBot (tendsto_abs_atBot_atTop)⟩

private lemma hasDerivAt_parabolicGaussKernel (F κ ξ q lam s : ℝ) :
    HasDerivAt (fun t : ℝ => parabolicGaussKernel F κ ξ q lam t)
      ((-zParam F ξ * ((lam + 2 * κ * s : ℝ) : ℂ) + Complex.I * (q : ℂ)) *
        parabolicGaussKernel F κ ξ q lam s) s := by
  unfold parabolicGaussKernel
  have harg : HasDerivAt
      (fun t : ℝ =>
        -zParam F ξ * (((lam * t + κ * t ^ 2 : ℝ) : ℂ)) + Complex.I * ((q * t : ℝ) : ℂ))
      (-zParam F ξ * ((lam + 2 * κ * s : ℝ) : ℂ) + Complex.I * (q : ℂ)) s := by
    have hpoly : HasDerivAt (fun t : ℝ => lam * t + κ * t ^ 2) (lam + 2 * κ * s) s := by
      have h1 : HasDerivAt (fun t : ℝ => lam * t) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      have h2 : HasDerivAt (fun t : ℝ => κ * t ^ 2) (2 * κ * s) s := by
        have := (hasDerivAt_pow 2 s).const_mul κ
        convert this using 1; ring
      exact h1.add h2
    have hlin : HasDerivAt (fun t : ℝ => q * t) q s := by
      simpa using (hasDerivAt_id s).const_mul q
    exact ((hpoly.ofReal_comp).const_mul (-zParam F ξ)).add ((hlin.ofReal_comp).const_mul Complex.I)
  simpa [mul_comm] using harg.cexp

/-- `k = 1` exact parabolic Gaussian moment via 1D integration by parts. -/
theorem integral_parabolicGauss_one {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ) (ξ q lam : ℝ) :
    ∫ s : ℝ, (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s =
      (Complex.I * (q : ℂ) / zParam F ξ) * parabolicGaussFactor F κ ξ q lam := by
  set z : ℂ := zParam F ξ
  have hz : z ≠ 0 := zParam_ne_zero hF ξ
  have hi0 : Integrable (fun s : ℝ => parabolicGaussKernel F κ ξ q lam s) := by
    simpa using integrable_poly_parabolicGauss hF hκ ξ q lam 0
  have hi1 : Integrable (fun s : ℝ =>
      (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) := by
    have h1 := integrable_poly_parabolicGauss hF hκ ξ q lam 1
    have hrew : (fun s : ℝ =>
        (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) =
        fun s => (lam : ℂ) * parabolicGaussKernel F κ ξ q lam s +
          (2 * (κ : ℂ)) * ((s : ℂ) ^ 1 * parabolicGaussKernel F κ ξ q lam s) := by
      funext s; push_cast; ring
    rw [hrew]
    exact (hi0.const_mul _).add (h1.const_mul _)
  have hftc :
      ∫ s : ℝ, ((-z * ((lam + 2 * κ * s : ℝ) : ℂ) + Complex.I * (q : ℂ)) *
        parabolicGaussKernel F κ ξ q lam s) = 0 := by
    have hlim := tendsto_poly_parabolicGauss_zero hF hκ ξ q lam 0
    have hlim0 :
        Tendsto (fun s : ℝ => parabolicGaussKernel F κ ξ q lam s) atTop (𝓝 0) ∧
        Tendsto (fun s : ℝ => parabolicGaussKernel F κ ξ q lam s) atBot (𝓝 0) := by
      simpa using hlim
    have hint : Integrable (fun s : ℝ =>
        (-z * ((lam + 2 * κ * s : ℝ) : ℂ) + Complex.I * (q : ℂ)) *
          parabolicGaussKernel F κ ξ q lam s) := by
      have hrew : (fun s : ℝ =>
          (-z * ((lam + 2 * κ * s : ℝ) : ℂ) + Complex.I * (q : ℂ)) *
            parabolicGaussKernel F κ ξ q lam s) =
          fun s => (-z) * ((((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) +
            (Complex.I * (q : ℂ)) * parabolicGaussKernel F κ ξ q lam s := by
        funext s; ring
      rw [hrew]
      exact (hi1.const_mul _).add (hi0.const_mul _)
    have h0 := integral_of_hasDerivAt_of_tendsto
      (fun s => hasDerivAt_parabolicGaussKernel F κ ξ q lam s) hint hlim0.2 hlim0.1
    simpa using h0
  have hsplit :
      ∫ s : ℝ, ((-z * ((lam + 2 * κ * s : ℝ) : ℂ) + Complex.I * (q : ℂ)) *
        parabolicGaussKernel F κ ξ q lam s) =
      (-z) * (∫ s : ℝ, (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) +
      (Complex.I * (q : ℂ)) * (∫ s : ℝ, parabolicGaussKernel F κ ξ q lam s) := by
    have hrew : (fun s : ℝ =>
        (-z * ((lam + 2 * κ * s : ℝ) : ℂ) + Complex.I * (q : ℂ)) *
          parabolicGaussKernel F κ ξ q lam s) =
        fun s => (-z) * ((((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) +
          (Complex.I * (q : ℂ)) * parabolicGaussKernel F κ ξ q lam s := by
      funext s; ring
    rw [hrew, integral_add (hi1.const_mul _) (hi0.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit, integral_parabolicGauss_zero hF hκ ξ q lam] at hftc
  have heq :
      z * (∫ s : ℝ, (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) =
        Complex.I * (q : ℂ) * parabolicGaussFactor F κ ξ q lam := by
    linear_combination -hftc
  calc ∫ s : ℝ, (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s
      = (z * (∫ s : ℝ, (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s)) /
          z := by
        rw [mul_div_cancel_left₀ _ hz]
    _ = (Complex.I * (q : ℂ) * parabolicGaussFactor F κ ξ q lam) / z := by rw [heq]
    _ = (Complex.I * (q : ℂ) / z) * parabolicGaussFactor F κ ξ q lam := by ring

/-- `k = 2` exact parabolic Gaussian moment via 1D integration by parts. -/
theorem integral_parabolicGauss_two {F κ : ℝ} (hF : 0 < F) (hκ : 0 < κ) (ξ q lam : ℝ) :
    ∫ s : ℝ, ((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s =
      (-((q : ℂ) / zParam F ξ) ^ 2 + 2 * (κ : ℂ) / zParam F ξ) *
        parabolicGaussFactor F κ ξ q lam := by
  set z : ℂ := zParam F ξ
  have hz : z ≠ 0 := zParam_ne_zero hF ξ
  have hi0 : Integrable (fun s : ℝ => parabolicGaussKernel F κ ξ q lam s) := by
    simpa using integrable_poly_parabolicGauss hF hκ ξ q lam 0
  have hi1 : Integrable (fun s : ℝ =>
      (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) := by
    have h1 := integrable_poly_parabolicGauss hF hκ ξ q lam 1
    have hrew : (fun s : ℝ =>
        (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) =
        fun s => (lam : ℂ) * parabolicGaussKernel F κ ξ q lam s +
          (2 * (κ : ℂ)) * ((s : ℂ) ^ 1 * parabolicGaussKernel F κ ξ q lam s) := by
      funext s; push_cast; ring
    rw [hrew]
    exact (hi0.const_mul _).add (h1.const_mul _)
  have hi2 : Integrable (fun s : ℝ =>
      ((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) := by
    have h1 := integrable_poly_parabolicGauss hF hκ ξ q lam 1
    have h2 := integrable_poly_parabolicGauss hF hκ ξ q lam 2
    have hrew : (fun s : ℝ =>
        ((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) =
        fun s => ((lam ^ 2 : ℝ) : ℂ) * parabolicGaussKernel F κ ξ q lam s +
          ((4 * lam * κ : ℝ) : ℂ) * ((s : ℂ) ^ 1 * parabolicGaussKernel F κ ξ q lam s) +
          ((4 * κ ^ 2 : ℝ) : ℂ) * ((s : ℂ) ^ 2 * parabolicGaussKernel F κ ξ q lam s) := by
      funext s; push_cast; ring
    rw [hrew]
    exact ((hi0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun t : ℝ => (((lam + 2 * κ * t : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam t)
      ((2 * (κ : ℂ)) * parabolicGaussKernel F κ ξ q lam s +
        (-z) * (((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) +
        (Complex.I * (q : ℂ)) * ((((lam + 2 * κ * s : ℝ) : ℂ)) *
          parabolicGaussKernel F κ ξ q lam s)) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => lam + 2 * κ * t) (0 + 2 * κ) s :=
      (hasDerivAt_const s lam).add (by simpa using (hasDerivAt_id s).const_mul (2 * κ))
    rw [zero_add] at h1
    have hl : HasDerivAt (fun t : ℝ => (((lam + 2 * κ * t : ℝ) : ℂ))) (2 * (κ : ℂ)) s := by
      simpa using h1.ofReal_comp
    have hprod := hl.mul (hasDerivAt_parabolicGaussKernel F κ ξ q lam s)
    convert hprod using 1
    push_cast; ring
  have hlim_fn : ∀ (l : Filter ℝ),
      Tendsto (fun s : ℝ => parabolicGaussKernel F κ ξ q lam s) l (𝓝 0) →
      Tendsto (fun s : ℝ => (s : ℂ) ^ 1 * parabolicGaussKernel F κ ξ q lam s) l (𝓝 0) →
      Tendsto (fun s : ℝ => (((lam + 2 * κ * s : ℝ) : ℂ)) *
        parabolicGaussKernel F κ ξ q lam s) l (𝓝 0) := by
    intro l h0 h1
    have hrew : (fun s : ℝ =>
        (((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) =
        fun s => (lam : ℂ) * parabolicGaussKernel F κ ξ q lam s +
          (2 * (κ : ℂ)) * ((s : ℂ) ^ 1 * parabolicGaussKernel F κ ξ q lam s) := by
      funext s; push_cast; ring
    rw [hrew]
    simpa using (h0.const_mul (lam : ℂ)).add (h1.const_mul (2 * (κ : ℂ)))
  have hl0 := tendsto_poly_parabolicGauss_zero hF hκ ξ q lam 0
  have hl1 := tendsto_poly_parabolicGauss_zero hF hκ ξ q lam 1
  have htop := hlim_fn atTop (by simpa using hl0.1) hl1.1
  have hbot := hlim_fn atBot (by simpa using hl0.2) hl1.2
  have hint : Integrable (fun s : ℝ =>
      (2 * (κ : ℂ)) * parabolicGaussKernel F κ ξ q lam s +
      (-z) * (((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) +
      (Complex.I * (q : ℂ)) * ((((lam + 2 * κ * s : ℝ) : ℂ)) *
        parabolicGaussKernel F κ ξ q lam s)) :=
    ((hi0.const_mul _).add (hi2.const_mul _)).add (hi1.const_mul _)
  have hftc : ∫ s : ℝ,
      ((2 * (κ : ℂ)) * parabolicGaussKernel F κ ξ q lam s +
      (-z) * (((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) +
      (Complex.I * (q : ℂ)) * ((((lam + 2 * κ * s : ℝ) : ℂ)) *
        parabolicGaussKernel F κ ξ q lam s)) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  have hadd1 := integral_add ((hi0.const_mul (2 * (κ : ℂ))).add (hi2.const_mul (-z)))
    (hi1.const_mul (Complex.I * (q : ℂ)))
  have hadd2 := integral_add (hi0.const_mul (2 * (κ : ℂ))) (hi2.const_mul (-z))
  simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
  rw [hadd1, hadd2, integral_parabolicGauss_zero hF hκ ξ q lam,
    integral_parabolicGauss_one hF hκ ξ q lam] at hftc
  have heq :
      z * (∫ s : ℝ, ((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) =
      (2 * (κ : ℂ) + Complex.I * (q : ℂ) * (Complex.I * (q : ℂ) / z)) *
        parabolicGaussFactor F κ ξ q lam := by
    linear_combination -hftc
  calc ∫ s : ℝ, ((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s
      = (z * (∫ s : ℝ, ((((lam + 2 * κ * s) ^ 2 : ℝ) : ℂ)) *
          parabolicGaussKernel F κ ξ q lam s)) / z := by
        rw [mul_div_cancel_left₀ _ hz]
    _ = ((2 * (κ : ℂ) + Complex.I * (q : ℂ) * (Complex.I * (q : ℂ) / z)) *
          parabolicGaussFactor F κ ξ q lam) / z := by rw [heq]
    _ = (-((q : ℂ) / z) ^ 2 + 2 * (κ : ℂ) / z) * parabolicGaussFactor F κ ξ q lam := by
        field_simp [hz]
        linear_combination (q : ℂ) ^ 2 * parabolicGaussFactor F κ ξ q lam * Complex.I_sq

/-! ## Section 2: Physical-Space Frozen Parabolic Tensor X-Ray & Curved Gauge Operators -/

/-- Parabolic ray shift vector `δ(s) = (λ s + κ(θ) s², s cos θ, s sin θ) ∈ ℝ³`. -/
def parabolicShift (a₁ a₂ b lam θ s : ℝ) : E3 :=
  let κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  (lam * s + κ * s ^ 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (s * Real.cos θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (s * Real.sin θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Parabolic ray `γ(x, λ, θ; s) = x + parabolicShift a₁ a₂ b lam θ s`. -/
def parabolicRay (a₁ a₂ b : ℝ) (x : E3) (lam θ s : ℝ) : E3 :=
  x + parabolicShift a₁ a₂ b lam θ s

/-- Tangent symmetric 2-tensor `γ'(s) ⊗ γ'(s)` in orthonormal `Sym²(ℝ³)` coordinates
`(u₀₀, u₁₁, u₂₂, √2 u₀₁, √2 u₀₂, √2 u₁₂)`. -/
def parabolicTensorVec (a₁ a₂ b lam θ s : ℝ) : Fin 6 → ℂ :=
  let w₁ : ℝ := Real.cos θ
  let w₂ : ℝ := Real.sin θ
  let κ : ℝ := bendForm a₁ a₂ b w₁ w₂
  let v₀ : ℝ := lam + 2 * κ * s
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun i => match i with
    | 0 => ((v₀ ^ 2 : ℝ) : ℂ)
    | 1 => ((w₁ ^ 2 : ℝ) : ℂ)
    | 2 => ((w₂ ^ 2 : ℝ) : ℂ)
    | 3 => s2 * ((v₀ * w₁ : ℝ) : ℂ)
    | 4 => s2 * ((v₀ * w₂ : ℝ) : ℂ)
    | 5 => s2 * ((w₁ * w₂ : ℝ) : ℂ)

/-- Exponentially-weighted frozen curved parabolic symmetric 2-tensor X-ray transform `I_F`. -/
def frozenTensorXRay (F a₁ a₂ b lam θ : ℝ) (u : Fin 6 → E3 → ℂ) (x : E3) : ℂ :=
  let κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  ∫ s : ℝ,
    ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
      ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s)

/-- Coordinate partial derivative `∂_k f(x)` along the `k`-th standard basis vector of `ℝ³`. -/
def coordDeriv (k : Fin 3) (f : E3 → ℂ) (x : E3) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))

/-- Physical-space curved scattering symmetric gradient `d_F^{curv}` mapping `ℝ³`-valued
vector fields (`Fin 3 → E3 → ℂ`) to symmetric 2-tensor fields (`Fin 6 → E3 → ℂ`). -/
def dScatCurvedOp (F a₁ a₂ b : ℝ) (v : Fin 3 → E3 → ℂ) : Fin 6 → E3 → ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun i x => match i with
    | 0 => coordDeriv 0 (v 0) x - (F : ℂ) * v 0 x
    | 1 => 2 * (a₁ : ℂ) * v 0 x + coordDeriv 1 (v 1) x
    | 2 => 2 * (a₂ : ℂ) * v 0 x + coordDeriv 2 (v 2) x
    | 3 => (coordDeriv 1 (v 0) x + coordDeriv 0 (v 1) x - (F : ℂ) * v 1 x) / s2
    | 4 => (coordDeriv 2 (v 0) x + coordDeriv 0 (v 2) x - (F : ℂ) * v 2 x) / s2
    | 5 => 2 * s2 * (b : ℂ) * v 0 x +
        (coordDeriv 2 (v 1) x + coordDeriv 1 (v 2) x) / s2

/-- Physical-space curved scattering solenoidal divergence
`div_F^{curv} = (d_F^{curv})^* : (Fin 6 → E3 → ℂ) → (Fin 3 → E3 → ℂ)`. -/
def divScatCurvedOp (F a₁ a₂ b : ℝ) (u : Fin 6 → E3 → ℂ) : Fin 3 → E3 → ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  fun j x => match j with
    | 0 => -(coordDeriv 0 (u 0) x + (F : ℂ) * u 0 x) +
        2 * (a₁ : ℂ) * u 1 x + 2 * (a₂ : ℂ) * u 2 x -
        coordDeriv 1 (u 3) x / s2 - coordDeriv 2 (u 4) x / s2 +
        2 * s2 * (b : ℂ) * u 5 x
    | 1 => -coordDeriv 1 (u 1) x -
        (coordDeriv 0 (u 3) x + (F : ℂ) * u 3 x) / s2 -
        coordDeriv 2 (u 5) x / s2
    | 2 => -coordDeriv 2 (u 2) x -
        (coordDeriv 0 (u 4) x + (F : ℂ) * u 4 x) / s2 -
        coordDeriv 1 (u 5) x / s2

private lemma hasDerivAt_parabolicRay (a₁ a₂ b : ℝ) (x : E3) (lam θ s : ℝ) :
    HasDerivAt (fun t : ℝ => parabolicRay a₁ a₂ b x lam θ t)
      ((lam + 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (Real.cos θ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (Real.sin θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) s := by
  unfold parabolicRay parabolicShift
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have h0 : HasDerivAt (fun t : ℝ => lam * t + κ * t ^ 2) (lam + 2 * κ * s) s := by
    have ha : HasDerivAt (fun t : ℝ => lam * t) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    have hb : HasDerivAt (fun t : ℝ => κ * t ^ 2) (2 * κ * s) s := by
      have := (hasDerivAt_pow 2 s).const_mul κ
      convert this using 1; ring
    exact ha.add hb
  have h1 : HasDerivAt (fun t : ℝ => t * Real.cos θ) (Real.cos θ) s := by
    simpa using (hasDerivAt_id s).mul_const (Real.cos θ)
  have h2 : HasDerivAt (fun t : ℝ => t * Real.sin θ) (Real.sin θ) s := by
    simpa using (hasDerivAt_id s).mul_const (Real.sin θ)
  have hs := ((h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (h2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  simpa using hs.const_add x

private lemma hasDerivAt_comp_parabolicRay {f : E3 → ℂ} (hf : Differentiable ℝ f)
    (a₁ a₂ b : ℝ) (x : E3) (lam θ s : ℝ) :
    HasDerivAt (fun t : ℝ => f (parabolicRay a₁ a₂ b x lam θ t))
      (((lam + 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s : ℝ) : ℂ) *
          coordDeriv 0 f (parabolicRay a₁ a₂ b x lam θ s) +
        (Real.cos θ : ℂ) * coordDeriv 1 f (parabolicRay a₁ a₂ b x lam θ s) +
        (Real.sin θ : ℂ) * coordDeriv 2 f (parabolicRay a₁ a₂ b x lam θ s)) s := by
  have hcomp := (hf (parabolicRay a₁ a₂ b x lam θ s)).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_parabolicRay a₁ a₂ b x lam θ s)
  have hlin :
      fderiv ℝ f (parabolicRay a₁ a₂ b x lam θ s)
        ((lam + 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s) •
            EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          Real.cos θ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          Real.sin θ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      (((lam + 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s : ℝ) : ℂ) *
          coordDeriv 0 f (parabolicRay a₁ a₂ b x lam θ s) +
        (Real.cos θ : ℂ) * coordDeriv 1 f (parabolicRay a₁ a₂ b x lam θ s) +
        (Real.sin θ : ℂ) * coordDeriv 2 f (parabolicRay a₁ a₂ b x lam θ s)) := by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Complex.real_smul, coordDeriv]
  rw [hlin] at hcomp
  exact hcomp

private lemma sqrt2_sq_c : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma sqrt2_ne_c : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

/-- **Physical-space curved scattering gauge invariance**: for every Schwartz vector field
`v : Fin 3 → 𝓢(E3, ℂ)` and strictly convex bend `κ(θ) > 0`, the frozen curved parabolic tensor
X-ray transform annihilates `d_F^{curv} v` identically at every `(x, λ, θ)`. -/
theorem frozenTensorXRay_dScatCurvedOp_eq_zero {F a₁ a₂ b lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (v : Fin 3 → 𝓢(E3, ℂ)) (x : E3) :
    frozenTensorXRay F a₁ a₂ b lam θ (dScatCurvedOp F a₁ a₂ b (fun j => v j)) x = 0 := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set w₁ := Real.cos θ
  set w₂ := Real.sin θ
  set γ : ℝ → E3 := parabolicRay a₁ a₂ b x lam θ
  set e : ℝ → ℂ := fun s => ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ)
  set P : ℝ → ℂ := fun s =>
    e s * ((((lam + 2 * κ * s : ℝ) : ℂ)) * v 0 (γ s) +
      (w₁ : ℂ) * v 1 (γ s) + (w₂ : ℂ) * v 2 (γ s))
  have hP_deriv : ∀ s : ℝ, HasDerivAt P
      (e s * ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
        dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)) s := by
    intro s
    have he : HasDerivAt e
        (((-F * (lam + 2 * κ * s) : ℝ) : ℂ) * e s) s := by
      have harg : HasDerivAt (fun t : ℝ => -F * (lam * t + κ * t ^ 2))
          (-F * (lam + 2 * κ * s)) s := by
        have ha : HasDerivAt (fun t : ℝ => lam * t) lam s := by
          simpa using (hasDerivAt_id s).const_mul lam
        have hb : HasDerivAt (fun t : ℝ => κ * t ^ 2) (2 * κ * s) s := by
          have := (hasDerivAt_pow 2 s).const_mul κ
          convert this using 1; ring
        exact (ha.add hb).const_mul (-F)
      simpa [e, mul_comm] using harg.exp.ofReal_comp
    have hv0 := hasDerivAt_comp_parabolicRay (((v 0).smooth 1).differentiable (by norm_num))
      a₁ a₂ b x lam θ s
    have hv1 := hasDerivAt_comp_parabolicRay (((v 1).smooth 1).differentiable (by norm_num))
      a₁ a₂ b x lam θ s
    have hv2 := hasDerivAt_comp_parabolicRay (((v 2).smooth 1).differentiable (by norm_num))
      a₁ a₂ b x lam θ s
    have hl1 : HasDerivAt (fun t : ℝ => lam + 2 * κ * t) (0 + 2 * κ) s :=
      (hasDerivAt_const s lam).add (by simpa using (hasDerivAt_id s).const_mul (2 * κ))
    rw [zero_add] at hl1
    have hl : HasDerivAt (fun t : ℝ => (((lam + 2 * κ * t : ℝ) : ℂ))) (2 * (κ : ℂ)) s := by
      simpa using hl1.ofReal_comp
    have hinner := ((hl.mul hv0).add (hv1.const_mul (w₁ : ℂ))).add (hv2.const_mul (w₂ : ℂ))
    have hmul := he.mul hinner
    convert hmul using 1
    simp only [Fin.sum_univ_six, parabolicTensorVec, dScatCurvedOp]
    have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := sqrt2_ne_c
    have hs2sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := sqrt2_sq_c
    have hcancel : ∀ a c : ℂ,
        (((Real.sqrt 2 : ℝ) : ℂ) * a) * (c / ((Real.sqrt 2 : ℝ) : ℂ)) = a * c := fun a c => by
      field_simp [hs2]
    have h5 :
        (((Real.sqrt 2 : ℝ) : ℂ) * ((w₁ * w₂ : ℝ) : ℂ)) *
          (2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * v 0 (γ s) +
            (coordDeriv 2 (v 1) (γ s) + coordDeriv 1 (v 2) (γ s)) / ((Real.sqrt 2 : ℝ) : ℂ)) =
        4 * (b : ℂ) * (w₁ : ℂ) * (w₂ : ℂ) * v 0 (γ s) +
          (w₁ : ℂ) * (w₂ : ℂ) * (coordDeriv 2 (v 1) (γ s) + coordDeriv 1 (v 2) (γ s)) := by
      rw [mul_add, hcancel]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← sq]; exact hs2sq
      push_cast
      linear_combination 2 * (b : ℂ) * (w₁ : ℂ) * (w₂ : ℂ) * v 0 (γ s) * hsq
    change e s * _ = _
    rw [hcancel, hcancel, h5]
    dsimp only [Pi.add_apply, Pi.mul_apply, κ, w₁, w₂, γ, bendForm]
    push_cast
    ring
  have hv_bdd : ∀ j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E3, ‖v j y‖ ≤ C := fun j =>
    ⟨SchwartzMap.seminorm ℝ 0 0 (v j), apply_nonneg _ _, fun y => by
      simpa using (v j).le_seminorm ℝ 0 0 y⟩
  have hdv_bdd : ∀ (j k : Fin 3), ∃ C : ℝ, 0 ≤ C ∧ ∀ y : E3, ‖coordDeriv k (v j) y‖ ≤ C := by
    intro j k
    refine ⟨SchwartzMap.seminorm ℝ 0 1 (v j), apply_nonneg _ _, fun y => ?_⟩
    have h1 := (v j).le_seminorm ℝ 0 1 y
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at h1
    have h2 : ‖coordDeriv k (v j) y‖ ≤ ‖fderiv ℝ (v j) y‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    rw [norm_single_E3 k, mul_one] at h2
    exact h2.trans h1
  obtain ⟨C0, hC0, hv0b⟩ := hv_bdd 0
  obtain ⟨C1, hC1, hv1b⟩ := hv_bdd 1
  obtain ⟨C2, hC2, hv2b⟩ := hv_bdd 2
  have hP_lim : Tendsto P atTop (𝓝 0) ∧ Tendsto P atBot (𝓝 0) := by
    have h0 := tendsto_poly_parabolicGauss_zero hF hκ 0 0 lam 0
    have h1 := tendsto_poly_parabolicGauss_zero hF hκ 0 0 lam 1
    have hdom : ∀ (l : Filter ℝ),
        Tendsto (fun s : ℝ => ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖) l (𝓝 0) →
        Tendsto (fun s : ℝ => ‖(s : ℂ) ^ 1 * parabolicGaussKernel F κ 0 0 lam s‖) l (𝓝 0) →
        Tendsto P l (𝓝 0) := by
      intro l ht0 ht1
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmaj : Tendsto (fun s : ℝ =>
          ((|lam| * C0 + C1 + C2) *
              ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖) +
            ((2 * κ * C0) *
              ‖(s : ℂ) ^ 1 * parabolicGaussKernel F κ 0 0 lam s‖)) l (𝓝 0) := by
        simpa using (ht0.const_mul (|lam| * C0 + C1 + C2)).add (ht1.const_mul (2 * κ * C0))
      refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) hmaj
      have hne : ‖e s‖ = Real.exp (-F * (lam * s + κ * s ^ 2)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hk0 : ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖ =
          Real.exp (-F * (lam * s + κ * s ^ 2)) := by
        simp [norm_parabolicGaussKernel]
      have hk1 : ‖(s : ℂ) ^ 1 * parabolicGaussKernel F κ 0 0 lam s‖ =
          |s| * Real.exp (-F * (lam * s + κ * s ^ 2)) := by
        rw [pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
      rw [hk0, hk1]
      calc ‖P s‖
          = ‖e s‖ * ‖(((lam + 2 * κ * s : ℝ) : ℂ)) * v 0 (γ s) +
              (w₁ : ℂ) * v 1 (γ s) + (w₂ : ℂ) * v 2 (γ s)‖ := norm_mul _ _
        _ ≤ Real.exp (-F * (lam * s + κ * s ^ 2)) *
              ((|lam| + 2 * κ * |s|) * C0 + C1 + C2) := by
            rw [hne]
            gcongr
            calc ‖(((lam + 2 * κ * s : ℝ) : ℂ)) * v 0 (γ s) +
                    (w₁ : ℂ) * v 1 (γ s) + (w₂ : ℂ) * v 2 (γ s)‖
                ≤ ‖(((lam + 2 * κ * s : ℝ) : ℂ)) * v 0 (γ s) + (w₁ : ℂ) * v 1 (γ s)‖ +
                    ‖(w₂ : ℂ) * v 2 (γ s)‖ := norm_add_le _ _
              _ ≤ ‖(((lam + 2 * κ * s : ℝ) : ℂ)) * v 0 (γ s)‖ +
                    ‖(w₁ : ℂ) * v 1 (γ s)‖ + ‖(w₂ : ℂ) * v 2 (γ s)‖ :=
                  add_le_add (norm_add_le _ _) le_rfl
              _ ≤ (|lam| + 2 * κ * |s|) * C0 + 1 * C1 + 1 * C2 := by
                  have hlin : |lam + 2 * κ * s| ≤ |lam| + 2 * κ * |s| := by
                    calc |lam + 2 * κ * s| ≤ |lam| + |2 * κ * s| := abs_add_le _ _
                      _ = |lam| + 2 * κ * |s| := by
                        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * κ)]
                  have hw1 : |w₁| ≤ 1 := Real.abs_cos_le_one θ
                  have hw2 : |w₂| ≤ 1 := Real.abs_sin_le_one θ
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  gcongr
                  · exact hv0b _
                  · exact hv1b _
                  · exact hv2b _
              _ = (|lam| + 2 * κ * |s|) * C0 + C1 + C2 := by ring
        _ = (|lam| * C0 + C1 + C2) * Real.exp (-F * (lam * s + κ * s ^ 2)) +
              2 * κ * C0 * (|s| * Real.exp (-F * (lam * s + κ * s ^ 2))) := by ring
    exact ⟨hdom atTop (tendsto_zero_iff_norm_tendsto_zero.1 h0.1)
        (tendsto_zero_iff_norm_tendsto_zero.1 h1.1),
      hdom atBot (tendsto_zero_iff_norm_tendsto_zero.1 h0.2)
        (tendsto_zero_iff_norm_tendsto_zero.1 h1.2)⟩
  have hint_d : Integrable (fun s : ℝ =>
      e s * ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
        dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)) := by
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hd_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 6) (y : E3),
        ‖dScatCurvedOp F a₁ a₂ b (fun j => v j) i y‖ ≤ M := by
      have hcomp : ∀ i : Fin 6, ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ y : E3,
          ‖dScatCurvedOp F a₁ a₂ b (fun j => v j) i y‖ ≤ Mi := by
        intro i
        obtain ⟨D00, _, hD00⟩ := hdv_bdd 0 0
        obtain ⟨D01, _, hD01⟩ := hdv_bdd 0 1
        obtain ⟨D02, _, hD02⟩ := hdv_bdd 0 2
        obtain ⟨D10, _, hD10⟩ := hdv_bdd 1 0
        obtain ⟨D11, _, hD11⟩ := hdv_bdd 1 1
        obtain ⟨D12, _, hD12⟩ := hdv_bdd 1 2
        obtain ⟨D20, _, hD20⟩ := hdv_bdd 2 0
        obtain ⟨D21, _, hD21⟩ := hdv_bdd 2 1
        obtain ⟨D22, _, hD22⟩ := hdv_bdd 2 2
        fin_cases i
        · refine ⟨D00 + F * C0, by positivity, fun y => ?_⟩
          simp only [dScatCurvedOp]
          calc ‖coordDeriv 0 (v 0) y - (F : ℂ) * v 0 y‖
              ≤ ‖coordDeriv 0 (v 0) y‖ + ‖(F : ℂ) * v 0 y‖ := norm_sub_le _ _
            _ ≤ D00 + F * C0 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF.le]
                exact add_le_add (hD00 y) (mul_le_mul_of_nonneg_left (hv0b y) hF.le)
        · refine ⟨2 * |a₁| * C0 + D11, by positivity, fun y => ?_⟩
          simp only [dScatCurvedOp]
          calc ‖2 * (a₁ : ℂ) * v 0 y + coordDeriv 1 (v 1) y‖
              ≤ ‖2 * (a₁ : ℂ) * v 0 y‖ + ‖coordDeriv 1 (v 1) y‖ := norm_add_le _ _
            _ ≤ 2 * |a₁| * C0 + D11 := by
                rw [norm_mul, norm_mul, hnorm2, Complex.norm_real, Real.norm_eq_abs]
                exact add_le_add (mul_le_mul_of_nonneg_left (hv0b y) (by positivity)) (hD11 y)
        · refine ⟨2 * |a₂| * C0 + D22, by positivity, fun y => ?_⟩
          simp only [dScatCurvedOp]
          calc ‖2 * (a₂ : ℂ) * v 0 y + coordDeriv 2 (v 2) y‖
              ≤ ‖2 * (a₂ : ℂ) * v 0 y‖ + ‖coordDeriv 2 (v 2) y‖ := norm_add_le _ _
            _ ≤ 2 * |a₂| * C0 + D22 := by
                rw [norm_mul, norm_mul, hnorm2, Complex.norm_real, Real.norm_eq_abs]
                exact add_le_add (mul_le_mul_of_nonneg_left (hv0b y) (by positivity)) (hD22 y)
        · refine ⟨(D01 + D10 + F * C1) / Real.sqrt 2, by positivity, fun y => ?_⟩
          simp only [dScatCurvedOp]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          gcongr
          calc ‖coordDeriv 1 (v 0) y + coordDeriv 0 (v 1) y - (F : ℂ) * v 1 y‖
              ≤ ‖coordDeriv 1 (v 0) y + coordDeriv 0 (v 1) y‖ + ‖(F : ℂ) * v 1 y‖ :=
                norm_sub_le _ _
            _ ≤ ‖coordDeriv 1 (v 0) y‖ + ‖coordDeriv 0 (v 1) y‖ + F * C1 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF.le]
                exact add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (hv1b y) hF.le)
            _ ≤ D01 + D10 + F * C1 := by linarith [hD01 y, hD10 y]
        · refine ⟨(D02 + D20 + F * C2) / Real.sqrt 2, by positivity, fun y => ?_⟩
          simp only [dScatCurvedOp]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          gcongr
          calc ‖coordDeriv 2 (v 0) y + coordDeriv 0 (v 2) y - (F : ℂ) * v 2 y‖
              ≤ ‖coordDeriv 2 (v 0) y + coordDeriv 0 (v 2) y‖ + ‖(F : ℂ) * v 2 y‖ :=
                norm_sub_le _ _
            _ ≤ ‖coordDeriv 2 (v 0) y‖ + ‖coordDeriv 0 (v 2) y‖ + F * C2 := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hF.le]
                exact add_le_add (norm_add_le _ _) (mul_le_mul_of_nonneg_left (hv2b y) hF.le)
            _ ≤ D02 + D20 + F * C2 := by linarith [hD02 y, hD20 y]
        · refine ⟨2 * Real.sqrt 2 * |b| * C0 + (D12 + D21) / Real.sqrt 2,
              by positivity, fun y => ?_⟩
          simp only [dScatCurvedOp]
          calc ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * v 0 y +
                  (coordDeriv 2 (v 1) y + coordDeriv 1 (v 2) y) / ((Real.sqrt 2 : ℝ) : ℂ)‖
              ≤ ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * v 0 y‖ +
                  ‖(coordDeriv 2 (v 1) y + coordDeriv 1 (v 2) y) / ((Real.sqrt 2 : ℝ) : ℂ)‖ :=
                norm_add_le _ _
            _ ≤ 2 * Real.sqrt 2 * |b| * C0 + (D12 + D21) / Real.sqrt 2 := by
                rw [norm_mul, norm_mul, norm_mul, hnorm2, norm_div, Complex.norm_real,
                  Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs]
                gcongr
                · exact hv0b y
                · exact (norm_add_le _ _).trans (add_le_add (hD12 y) (hD21 y))
      choose M hM0 hMb using hcomp
      refine ⟨∑ i : Fin 6, M i, Finset.sum_nonneg fun i _ => hM0 i, fun i y =>
        (hMb i y).trans (Finset.single_le_sum (fun j _ => hM0 j) (Finset.mem_univ i))⟩
    obtain ⟨M, hM0, hMb⟩ := hd_bdd
    have hi0 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 0).norm
    have hi1 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 1).norm
    have hi2 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 2).norm
    have hmaj : Integrable (fun s : ℝ =>
        (M * (2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| + 4)) *
          ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖ +
        (M * (4 * Real.sqrt 2 * κ)) *
          ‖(s : ℂ) ^ 1 * parabolicGaussKernel F κ 0 0 lam s‖ +
        (M * (8 * κ ^ 2)) *
          ‖(s : ℂ) ^ 2 * parabolicGaussKernel F κ 0 0 lam s‖) :=
      ((hi0.const_mul _).add (hi1.const_mul _)).add (hi2.const_mul _)
    have hcont_d : Continuous (fun s : ℝ =>
        e s * ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
          dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)) := by
      have hcd_cont : ∀ (j k : Fin 3), Continuous (coordDeriv k (v j)) := fun j k => by
        unfold coordDeriv
        exact (((v j).smooth 2).continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hγ_cont : Continuous γ := by
        unfold γ parabolicRay parabolicShift; fun_prop
      have he_cont : Continuous e := by unfold e; fun_prop
      refine he_cont.mul (continuous_sum _ _ fun i _ => ?_)
      have hv_cont : Continuous (fun s => parabolicTensorVec a₁ a₂ b lam θ s i) := by
        fin_cases i <;> (simp only [parabolicTensorVec]; fun_prop)
      have hcd00 := (hcd_cont 0 0).comp hγ_cont
      have hcd01 := (hcd_cont 0 1).comp hγ_cont
      have hcd02 := (hcd_cont 0 2).comp hγ_cont
      have hcd10 := (hcd_cont 1 0).comp hγ_cont
      have hcd11 := (hcd_cont 1 1).comp hγ_cont
      have hcd12 := (hcd_cont 1 2).comp hγ_cont
      have hcd20 := (hcd_cont 2 0).comp hγ_cont
      have hcd21 := (hcd_cont 2 1).comp hγ_cont
      have hcd22 := (hcd_cont 2 2).comp hγ_cont
      have hv0c := (v 0).continuous.comp hγ_cont
      have hv1c := (v 1).continuous.comp hγ_cont
      have hv2c := (v 2).continuous.comp hγ_cont
      have hd_cont : Continuous (fun s => dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)) := by
        fin_cases i
        · exact hcd00.sub (continuous_const.mul hv0c)
        · exact (continuous_const.mul hv0c).add hcd11
        · exact (continuous_const.mul hv0c).add hcd22
        · exact ((hcd01.add hcd10).sub (continuous_const.mul hv1c)).div_const _
        · exact ((hcd02.add hcd20).sub (continuous_const.mul hv2c)).div_const _
        · exact (continuous_const.mul hv0c).add ((hcd12.add hcd21).div_const _)
      exact hv_cont.mul hd_cont
    refine hmaj.mono' hcont_d.aestronglyMeasurable (.of_forall fun s => ?_)
    have hne : ‖e s‖ = Real.exp (-F * (lam * s + κ * s ^ 2)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hk0 : ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖ =
        Real.exp (-F * (lam * s + κ * s ^ 2)) := by simp [norm_parabolicGaussKernel]
    have hk1 : ‖(s : ℂ) ^ 1 * parabolicGaussKernel F κ 0 0 lam s‖ =
        |s| * Real.exp (-F * (lam * s + κ * s ^ 2)) := by
      rw [pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
    have hk2 : ‖(s : ℂ) ^ 2 * parabolicGaussKernel F κ 0 0 lam s‖ =
        |s| ^ 2 * Real.exp (-F * (lam * s + κ * s ^ 2)) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
    rw [hk0, hk1, hk2, norm_mul, hne]
    have hsum_vec : ∑ i : Fin 6, ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ≤
        (2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| + 4) +
          (4 * Real.sqrt 2 * κ) * |s| + (8 * κ ^ 2) * |s| ^ 2 := by
      have hw1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      have hw2 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
      have hw1sq : |Real.cos θ ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (Real.cos θ)]
      have hw2sq : |Real.sin θ ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (Real.sin θ)]
      have hprod : |Real.cos θ * Real.sin θ| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
        exact h
      have hv0sq : |(lam + 2 * κ * s) ^ 2| ≤ 2 * lam ^ 2 + 8 * κ ^ 2 * |s| ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), sq_abs]
        nlinarith [sq_nonneg (lam - 2 * κ * s)]
      have hv0abs : |lam + 2 * κ * s| ≤ |lam| + 2 * κ * |s| := by
        calc |lam + 2 * κ * s| ≤ |lam| + |2 * κ * s| := abs_add_le _ _
          _ = |lam| + 2 * κ * |s| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * κ)]
      have h3 : |lam + 2 * κ * s| * |Real.cos θ| ≤ |lam| + 2 * κ * |s| :=
        (mul_le_of_le_one_right (abs_nonneg _) hw1).trans hv0abs
      have h4 : |lam + 2 * κ * s| * |Real.sin θ| ≤ |lam| + 2 * κ * |s| :=
        (mul_le_of_le_one_right (abs_nonneg _) hw2).trans hv0abs
      have hprod' : |Real.cos θ| * |Real.sin θ| ≤ 1 := by rwa [← abs_mul]
      have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      simp only [Fin.sum_univ_six, parabolicTensorVec, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hsqrt_nn]
      dsimp only [κ] at hv0sq h3 h4 ⊢
      nlinarith
    have hsum_le :
        ‖∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
          dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)‖ ≤
        M * ((2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| + 4) +
          (4 * Real.sqrt 2 * κ) * |s| + (8 * κ ^ 2) * |s| ^ 2) := by
      calc ‖∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
              dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)‖
          ≤ ∑ i : Fin 6, ‖parabolicTensorVec a₁ a₂ b lam θ s i *
              dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin 6, ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ * M := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hMb i (γ s)) (norm_nonneg _)
        _ = (∑ i : Fin 6, ‖parabolicTensorVec a₁ a₂ b lam θ s i‖) * M := by
            rw [← Finset.sum_mul]
        _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hsum_vec hM0
    calc Real.exp (-F * (lam * s + κ * s ^ 2)) *
          ‖∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
            dScatCurvedOp F a₁ a₂ b (fun j => v j) i (γ s)‖
        ≤ Real.exp (-F * (lam * s + κ * s ^ 2)) *
            (M * ((2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| + 4) +
              (4 * Real.sqrt 2 * κ) * |s| + (8 * κ ^ 2) * |s| ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
      _ = _ := by ring
  simpa [frozenTensorXRay, e, γ] using
    integral_of_hasDerivAt_of_tendsto hP_deriv hint_d hP_lim.2 hP_lim.1

/-! ## Section 3: Fourier Multiplier Formulas for `I_F` and `div_F^{curv}` -/

private lemma parabolicTensorVec_norm_le {a₁ a₂ b lam θ s : ℝ}
    (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (i : Fin 6) :
    ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ≤
      (2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| + 2) +
        (4 * Real.sqrt 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * |s| +
        (8 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ^ 2) * |s| ^ 2 := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have hw1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hw2 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  have hsq2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hv0abs : |lam + 2 * κ * s| ≤ |lam| + 2 * κ * |s| := by
    calc |lam + 2 * κ * s| ≤ |lam| + |2 * κ * s| := abs_add_le _ _
      _ = |lam| + 2 * κ * |s| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * κ)]
  have hv0sq : |(lam + 2 * κ * s) ^ 2| ≤ 2 * lam ^ 2 + 8 * κ ^ 2 * |s| ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), sq_abs]
    nlinarith [sq_nonneg (lam - 2 * κ * s)]
  have hnn_tail : 0 ≤ 2 * Real.sqrt 2 * |lam| + 2 + 4 * Real.sqrt 2 * κ * |s| := by positivity
  have hnn_all : 0 ≤ 2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| +
      4 * Real.sqrt 2 * κ * |s| + 8 * κ ^ 2 * |s| ^ 2 := by positivity
  fin_cases i
  · simp only [parabolicTensorVec, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [κ] at hv0sq hnn_tail ⊢; linarith
  · simp only [parabolicTensorVec, Complex.norm_real, Real.norm_eq_abs]
    have hc : |Real.cos θ ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (Real.cos θ)]
    dsimp only [κ] at hnn_all ⊢; linarith
  · simp only [parabolicTensorVec, Complex.norm_real, Real.norm_eq_abs]
    have hs : |Real.sin θ ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg (Real.sin θ)]
    dsimp only [κ] at hnn_all ⊢; linarith
  · simp only [parabolicTensorVec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsq2nn]
    have h3 : |lam + 2 * κ * s| * |Real.cos θ| ≤ |lam| + 2 * κ * |s| :=
      (mul_le_of_le_one_right (abs_nonneg _) hw1).trans hv0abs
    have h4 := mul_le_mul_of_nonneg_left h3 hsq2nn
    have h5 : 0 ≤ Real.sqrt 2 * |lam| := by positivity
    have h6 : 0 ≤ 2 * Real.sqrt 2 * κ * |s| := by positivity
    dsimp only [κ] at h4 h6 ⊢
    nlinarith [sq_nonneg lam, sq_nonneg (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * |s|)]
  · simp only [parabolicTensorVec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsq2nn]
    have h3 : |lam + 2 * κ * s| * |Real.sin θ| ≤ |lam| + 2 * κ * |s| :=
      (mul_le_of_le_one_right (abs_nonneg _) hw2).trans hv0abs
    have h4 := mul_le_mul_of_nonneg_left h3 hsq2nn
    have h5 : 0 ≤ Real.sqrt 2 * |lam| := by positivity
    have h6 : 0 ≤ 2 * Real.sqrt 2 * κ * |s| := by positivity
    dsimp only [κ] at h4 h6 ⊢
    nlinarith [sq_nonneg lam, sq_nonneg (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * |s|)]
  · simp only [parabolicTensorVec, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsq2nn]
    have h5 : |Real.cos θ| * |Real.sin θ| ≤ 1 := by
      nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ)]
    have h6 : Real.sqrt 2 * (|Real.cos θ| * |Real.sin θ|) ≤ 2 := by nlinarith
    dsimp only [κ] at hnn_all ⊢; linarith

private lemma integrable_weight_tensorVec {F a₁ a₂ b lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (i : Fin 6) :
    Integrable (fun s : ℝ =>
      Real.exp (-F * (lam * s + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s ^ 2)) *
        ‖parabolicTensorVec a₁ a₂ b lam θ s i‖) := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have hi0 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 0).norm
  have hi1 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 1).norm
  have hi2 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 2).norm
  have hmaj : Integrable (fun s : ℝ =>
      (2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| + 2) *
        ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖ +
      (4 * Real.sqrt 2 * κ) *
        ‖(s : ℂ) ^ 1 * parabolicGaussKernel F κ 0 0 lam s‖ +
      (8 * κ ^ 2) *
        ‖(s : ℂ) ^ 2 * parabolicGaussKernel F κ 0 0 lam s‖) :=
    ((hi0.const_mul _).add (hi1.const_mul _)).add (hi2.const_mul _)
  have hcont : Continuous (fun s : ℝ =>
      Real.exp (-F * (lam * s + κ * s ^ 2)) * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖) := by
    have hv : Continuous (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i) := by
      fin_cases i <;> (simp only [parabolicTensorVec]; fun_prop)
    exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-F * (lam * s + κ * s ^ 2))).mul
      hv.norm
  refine hmaj.mono' hcont.aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  have hk0 : ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖ =
      Real.exp (-F * (lam * s + κ * s ^ 2)) := by simp [norm_parabolicGaussKernel]
  have hk1 : ‖(s : ℂ) ^ 1 * parabolicGaussKernel F κ 0 0 lam s‖ =
      |s| * Real.exp (-F * (lam * s + κ * s ^ 2)) := by
    rw [pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
  have hk2 : ‖(s : ℂ) ^ 2 * parabolicGaussKernel F κ 0 0 lam s‖ =
      |s| ^ 2 * Real.exp (-F * (lam * s + κ * s ^ 2)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
  rw [hk0, hk1, hk2]
  have hle := mul_le_mul_of_nonneg_left
    (parabolicTensorVec_norm_le (lam := lam) (s := s) hκ i)
    (Real.exp_pos (-F * (lam * s + κ * s ^ 2))).le
  dsimp only [κ] at hle ⊢
  linarith only [hle]

private lemma integrable_weight_tensorVec_sq {F a₁ a₂ b lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (i : Fin 6) :
    Integrable (fun s : ℝ =>
      Real.exp (-F * (lam * s + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s ^ 2)) *
        ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2) := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set A := 2 * lam ^ 2 + 2 * Real.sqrt 2 * |lam| + 2
  set B := 4 * Real.sqrt 2 * κ
  set C := 8 * κ ^ 2
  have hi0 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 0).norm
  have hi2 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 2).norm
  have hi4 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 4).norm
  have hmaj : Integrable (fun s : ℝ =>
      (3 * A ^ 2) * ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖ +
      (3 * B ^ 2) * ‖(s : ℂ) ^ 2 * parabolicGaussKernel F κ 0 0 lam s‖ +
      (3 * C ^ 2) * ‖(s : ℂ) ^ 4 * parabolicGaussKernel F κ 0 0 lam s‖) :=
    ((hi0.const_mul _).add (hi2.const_mul _)).add (hi4.const_mul _)
  have hcont : Continuous (fun s : ℝ =>
      Real.exp (-F * (lam * s + κ * s ^ 2)) * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2) := by
    have hv : Continuous (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i) := by
      fin_cases i <;> (simp only [parabolicTensorVec]; fun_prop)
    exact (by fun_prop : Continuous fun s : ℝ => Real.exp (-F * (lam * s + κ * s ^ 2))).mul
      (hv.norm.pow 2)
  refine hmaj.mono' hcont.aestronglyMeasurable (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hk0 : ‖(s : ℂ) ^ 0 * parabolicGaussKernel F κ 0 0 lam s‖ =
      Real.exp (-F * (lam * s + κ * s ^ 2)) := by simp [norm_parabolicGaussKernel]
  have hk2 : ‖(s : ℂ) ^ 2 * parabolicGaussKernel F κ 0 0 lam s‖ =
      |s| ^ 2 * Real.exp (-F * (lam * s + κ * s ^ 2)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
  have hk4 : ‖(s : ℂ) ^ 4 * parabolicGaussKernel F κ 0 0 lam s‖ =
      |s| ^ 4 * Real.exp (-F * (lam * s + κ * s ^ 2)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_parabolicGaussKernel]
  rw [hk0, hk2, hk4]
  have h1 : ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ≤ A + B * |s| + C * |s| ^ 2 :=
    parabolicTensorVec_norm_le (lam := lam) (s := s) hκ i
  have hsq : ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2 ≤
      3 * A ^ 2 + 3 * B ^ 2 * |s| ^ 2 + 3 * C ^ 2 * |s| ^ 4 := by
    have h2 : ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2 ≤ (A + B * |s| + C * |s| ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (A + B * |s| + C * |s| ^ 2) ^ 2 ≤
        3 * A ^ 2 + 3 * B ^ 2 * |s| ^ 2 + 3 * C ^ 2 * |s| ^ 4 := by
      nlinarith [sq_nonneg (A - B * |s|), sq_nonneg (A - C * |s| ^ 2),
        sq_nonneg (B * |s| - C * |s| ^ 2)]
    exact h2.trans h3
  have hle := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-F * (lam * s + κ * s ^ 2))).le
  dsimp only [κ] at hle ⊢
  linarith only [hle]

/-- Joint product integrability on `E3 × ℝ` for the Fubini swap in `fourier_frozenTensorXRay`. -/
private lemma integrable_prod_frozenTensorXRay {F a₁ a₂ b lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (u : Fin 6 → 𝓢(E3, ℂ)) (i : Fin 6) :
    Integrable (fun p : E3 × ℝ =>
      ((Real.exp (-F * (lam * p.2 +
          bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.2 ^ 2)) : ℝ) : ℂ) *
        parabolicTensorVec a₁ a₂ b lam θ p.2 i *
        u i (parabolicRay a₁ a₂ b p.1 lam θ p.2)) := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have hcont : Continuous (fun p : E3 × ℝ =>
      ((Real.exp (-F * (lam * p.2 + κ * p.2 ^ 2)) : ℝ) : ℂ) *
        parabolicTensorVec a₁ a₂ b lam θ p.2 i *
        u i (parabolicRay a₁ a₂ b p.1 lam θ p.2)) := by
    have hv : Continuous (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i) := by
      fin_cases i <;> (simp only [parabolicTensorVec]; fun_prop)
    have hγ : Continuous (fun p : E3 × ℝ => parabolicRay a₁ a₂ b p.1 lam θ p.2) := by
      unfold parabolicRay parabolicShift; fun_prop
    exact ((Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun p : E3 × ℝ => Real.exp (-F * (lam * p.2 + κ * p.2 ^ 2)))).mul
      (hv.comp continuous_snd)).mul ((u i).continuous.comp hγ)
  rw [Measure.volume_eq_prod, integrable_prod_iff' hcont.aestronglyMeasurable]
  constructor
  · refine .of_forall fun s => ?_
    have hshift : Integrable (fun x : E3 => u i (x + parabolicShift a₁ a₂ b lam θ s)) :=
      (u i).integrable.comp_add_right (parabolicShift a₁ a₂ b lam θ s)
    exact (hshift.const_mul (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
      parabolicTensorVec a₁ a₂ b lam θ s i)).congr (.of_forall fun x => by
        simp only [parabolicRay, mul_assoc])
  · have hEq : (fun s : ℝ => ∫ x : E3,
        ‖((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
          parabolicTensorVec a₁ a₂ b lam θ s i *
          u i (parabolicRay a₁ a₂ b x lam θ s)‖) =
        fun s : ℝ =>
          (Real.exp (-F * (lam * s + κ * s ^ 2)) * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖) *
            ∫ x : E3, ‖u i x‖ := by
      funext s
      simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [integral_const_mul]
      congr 1
      simpa [parabolicRay] using
        integral_add_right_eq_self (fun x : E3 => ‖u i x‖) (parabolicShift a₁ a₂ b lam θ s)
    rw [hEq]
    exact (integrable_weight_tensorVec hF hκ i).mul_const _

/-- `frozenTensorXRay` of a Schwartz tensor field is integrable on `E3`. -/
theorem integrable_frozenTensorXRay {F a₁ a₂ b lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    Integrable (frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i)) := by
  have hsum : Integrable (fun p : E3 × ℝ =>
      ((Real.exp (-F * (lam * p.2 +
          bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.2 ^ 2)) : ℝ) : ℂ) *
        ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ p.2 i *
          u i (parabolicRay a₁ a₂ b p.1 lam θ p.2)) := by
    have hrew : (fun p : E3 × ℝ =>
        ((Real.exp (-F * (lam * p.2 +
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.2 ^ 2)) : ℝ) : ℂ) *
          ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ p.2 i *
            u i (parabolicRay a₁ a₂ b p.1 lam θ p.2)) =
        fun p => ∑ i : Fin 6,
          ((Real.exp (-F * (lam * p.2 +
              bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * p.2 ^ 2)) : ℝ) : ℂ) *
            parabolicTensorVec a₁ a₂ b lam θ p.2 i *
            u i (parabolicRay a₁ a₂ b p.1 lam θ p.2) := by
      funext p; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact integrable_sum _ _ fun i _ => integrable_prod_frozenTensorXRay hF hκ u i
  exact hsum.integral_prod_left

/-- `frozenTensorXRay` of a Schwartz tensor field lies in `L²(E3)`. -/
theorem memLp_two_frozenTensorXRay {F a₁ a₂ b lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    MemLp (frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i)) 2 := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set e : ℝ → ℝ := fun s => Real.exp (-F * (lam * s + κ * s ^ 2))
  have hint1 := integrable_frozenTensorXRay (lam := lam) hF hκ u
  have he_int : Integrable e := by
    have h0 := (integrable_poly_parabolicGauss hF hκ 0 0 lam 0).norm
    exact h0.congr (.of_forall fun s => by simp [e, norm_parabolicGaussKernel])
  have hv2_int : ∀ i : Fin 6, Integrable (fun s : ℝ =>
      e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2) :=
    fun i => integrable_weight_tensorVec_sq hF hκ i
  set C_v : ℝ := ∑ i : Fin 6, ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2
  have hpt_sq : ∀ x : E3,
      ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2 ≤
        (6 * C_v) * ∫ s : ℝ, e s * ∑ i : Fin 6, ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2 := by
    intro x
    have hf1 : ∀ i : Fin 6, Integrable (fun s : ℝ =>
        e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
          ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖) := by
      intro i
      set M := SchwartzMap.seminorm ℝ 0 0 (u i)
      refine ((integrable_weight_tensorVec (lam := lam) hF hκ i).mul_const M).mono' ?_
        (.of_forall fun s => ?_)
      · have hv : Continuous (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i) := by
          fin_cases i <;> (simp only [parabolicTensorVec]; fun_prop)
        have hγ : Continuous (fun s : ℝ => parabolicRay a₁ a₂ b x lam θ s) := by
          unfold parabolicRay parabolicShift; fun_prop
        exact (((by fun_prop : Continuous e).mul hv.norm).mul
          ((u i).continuous.comp hγ).norm).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hle : ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ≤ M := by
          simpa using (u i).le_seminorm ℝ 0 0 (parabolicRay a₁ a₂ b x lam θ s)
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hnorm_le :
        ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ≤
          ∑ i : Fin 6, ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
            ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ := by
      calc ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖
          ≤ ∫ s : ℝ, ‖((e s : ℝ) : ℂ) * ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
              u i (parabolicRay a₁ a₂ b x lam θ s)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ s : ℝ, ∑ i : Fin 6, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
              ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
              (integrable_sum _ _ fun i _ => hf1 i) (.of_forall fun s => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            calc e s * ‖∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
                    u i (parabolicRay a₁ a₂ b x lam θ s)‖
                ≤ e s * ∑ i : Fin 6, ‖parabolicTensorVec a₁ a₂ b lam θ s i *
                    u i (parabolicRay a₁ a₂ b x lam θ s)‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
              _ = ∑ i : Fin 6, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
                    ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
                    rw [norm_mul, mul_assoc]
        _ = ∑ i : Fin 6, ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
              ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ :=
            integral_sum _ _ fun i _ => hf1 i
    have hcs_i : ∀ i : Fin 6,
        (∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
          ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖) ^ 2 ≤
        (∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2) *
          (∫ s : ℝ, e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2) := by
      intro i
      set A := ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2
      set B := ∫ s : ℝ, e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2
      set K := ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
          ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖
      have hu2_i : Integrable (fun s : ℝ =>
          e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2) := by
        set M := SchwartzMap.seminorm ℝ 0 0 (u i)
        refine (he_int.mul_const (M ^ 2)).mono' ?_ (.of_forall fun s => ?_)
        · have hγ : Continuous (fun s : ℝ => parabolicRay a₁ a₂ b x lam θ s) := by
            unfold parabolicRay parabolicShift; fun_prop
          exact ((by fun_prop : Continuous e).mul
            (((u i).continuous.comp hγ).norm.pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
          have hle : ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ≤ M := by
            simpa using (u i).le_seminorm ℝ 0 0 (parabolicRay a₁ a₂ b x lam θ s)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)
            (Real.exp_pos _).le
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * K + B := by
        intro t
        have hcomb : t ^ 2 * A - 2 * t * K + B =
            ∫ s : ℝ, e s * (t * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ -
              ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖) ^ 2 := by
          have hrew : (fun s : ℝ =>
              e s * (t * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ -
                ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖) ^ 2) =
              fun s => ((t ^ 2) * (e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2) -
                (2 * t) * (e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
                  ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖)) +
                (e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2) := by
            funext s; ring
          have ha1 := integral_add (((hv2_int i).const_mul (t ^ 2)).sub ((hf1 i).const_mul (2 * t)))
            hu2_i
          have ha2 := integral_sub ((hv2_int i).const_mul (t ^ 2)) ((hf1 i).const_mul (2 * t))
          simp only [Pi.sub_apply, integral_const_mul] at ha1 ha2
          rw [hrew, ha1, ha2]
        rw [hcomb]
        exact integral_nonneg fun s => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hA0 : 0 ≤ A := integral_nonneg fun s => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      by_cases hAz : A = 0
      · have hK0 : K = 0 := by
          by_contra hKne
          have h3 := hquad ((|B| + 1) / K)
          rw [hAz, mul_zero, zero_sub] at h3
          have h4 : 2 * ((|B| + 1) / K) * K = 2 * (|B| + 1) := by field_simp [hKne]
          have h5 : B ≤ |B| := le_abs_self B
          have h6 : 0 ≤ |B| := abs_nonneg B
          linarith
        rw [hK0, hAz]; norm_num
      · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAz)
        have hq := hquad (K / A)
        have : (K / A) ^ 2 * A - 2 * (K / A) * K + B = B - K ^ 2 / A := by
          field_simp [hAp.ne']; ring
        rw [this] at hq
        have hle : K ^ 2 / A ≤ B := by linarith
        have hmul := (div_le_iff₀ hAp).1 hle
        linarith
    have hfin := sq_sum6_le (fun i : Fin 6 =>
      ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
        ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖)
    calc ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2
        ≤ (∑ i : Fin 6, ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
            ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ 6 * ∑ i : Fin 6, (∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ *
            ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖) ^ 2 := hfin
      _ ≤ 6 * ∑ i : Fin 6,
            (∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s i‖ ^ 2) *
              (∫ s : ℝ, e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2) := by
          gcongr with i; exact hcs_i i
      _ ≤ 6 * ∑ i : Fin 6, C_v * ∫ s : ℝ, e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2 := by
          gcongr with i
          exact Finset.single_le_sum
            (f := fun j => ∫ s : ℝ, e s * ‖parabolicTensorVec a₁ a₂ b lam θ s j‖ ^ 2)
            (fun j _ => integral_nonneg fun s => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            (Finset.mem_univ i)
      _ = (6 * C_v) * ∑ i : Fin 6, ∫ s : ℝ, e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ = (6 * C_v) * ∫ s : ℝ, e s * ∑ i : Fin 6, ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2 := by
          congr 1
          have hi_each : ∀ i : Fin 6, Integrable (fun s : ℝ =>
              e s * ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2) := by
            intro i
            set M := SchwartzMap.seminorm ℝ 0 0 (u i)
            refine (he_int.mul_const (M ^ 2)).mono' ?_ (.of_forall fun s => ?_)
            · have hγ : Continuous (fun s : ℝ => parabolicRay a₁ a₂ b x lam θ s) := by
                unfold parabolicRay parabolicShift; fun_prop
              exact ((by fun_prop : Continuous e).mul
                (((u i).continuous.comp hγ).norm.pow 2)).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
              have hle : ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ≤ M := by
                simpa using (u i).le_seminorm ℝ 0 0 (parabolicRay a₁ a₂ b x lam θ s)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2)
                (Real.exp_pos _).le
          rw [← integral_sum _ _ fun i _ => hi_each i]
          refine integral_congr_ae (.of_forall fun s => ?_)
          dsimp only
          rw [Finset.mul_sum]
  have hprod_sq : Integrable (fun p : E3 × ℝ =>
      e p.2 * ∑ i : Fin 6, ‖u i (parabolicRay a₁ a₂ b p.1 lam θ p.2)‖ ^ 2) := by
    have hcont : Continuous (fun p : E3 × ℝ =>
        e p.2 * ∑ i : Fin 6, ‖u i (parabolicRay a₁ a₂ b p.1 lam θ p.2)‖ ^ 2) := by
      have hγ : Continuous (fun p : E3 × ℝ => parabolicRay a₁ a₂ b p.1 lam θ p.2) := by
        unfold parabolicRay parabolicShift; fun_prop
      exact ((by fun_prop : Continuous e).comp continuous_snd).mul
        (continuous_sum _ _ fun i _ => (((u i).continuous.comp hγ).norm.pow 2))
    rw [Measure.volume_eq_prod, integrable_prod_iff' hcont.aestronglyMeasurable]
    constructor
    · refine .of_forall fun s => ?_
      refine (integrable_sum _ _ fun i _ => ?_).const_mul (e s)
      have h2 : Integrable (fun x : E3 => ‖u i x‖ ^ 2) :=
        ((u i).memLp 2).integrable_norm_pow two_ne_zero
      simpa [parabolicRay] using h2.comp_add_right (parabolicShift a₁ a₂ b lam θ s)
    · have hEq : (fun s : ℝ => ∫ x : E3,
          ‖e s * ∑ i : Fin 6, ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2‖) =
          fun s : ℝ => e s * ∑ i : Fin 6, ∫ x : E3, ‖u i x‖ ^ 2 := by
        funext s
        have hnn : ∀ x : E3, ‖e s * ∑ i : Fin 6, ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2‖ =
            e s * ∑ i : Fin 6, ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ^ 2 := fun x =>
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        simp_rw [hnn, integral_const_mul]
        congr 1
        rw [integral_sum _ _ fun i _ =>
          (((u i).memLp 2).integrable_norm_pow two_ne_zero).comp_add_right _]
        refine Finset.sum_congr rfl fun i _ => ?_
        simpa [parabolicRay] using
          integral_add_right_eq_self (fun x : E3 => ‖u i x‖ ^ 2) (parabolicShift a₁ a₂ b lam θ s)
      rw [hEq]
      exact he_int.mul_const _
  have hsq_int : Integrable (fun x : E3 =>
      ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) := by
    refine (hprod_sq.integral_prod_left.const_mul (6 * C_v)).mono'
      (hint1.aestronglyMeasurable.norm.pow 2) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_sq x
  exact (memLp_two_iff_integrable_sq_norm hint1.aestronglyMeasurable).2 hsq_int

/-- **Exact Fourier multiplier formula for `frozenTensorXRay`**:
`𝓕 (I_F u(·; λ, θ))(ν) = I₀(F, κ(θ), 2π ν₀, q, λ) · rayEval(2π ν, θ; 𝓕 u(ν))`, where
`q = 2π (ν₁ cos θ + ν₂ sin θ)`. -/
theorem fourier_frozenTensorXRay {F a₁ a₂ b lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    (u : Fin 6 → 𝓢(E3, ℂ)) (ν : E3) :
    𝓕 (frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i)) ν =
      parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
        (2 * Real.pi * ν 0) (2 * Real.pi * (ν 1 * Real.cos θ + ν 2 * Real.sin θ)) lam *
      rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
        (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set ξ := 2 * Real.pi * ν 0
  set e₁ := 2 * Real.pi * ν 1
  set e₂ := 2 * Real.pi * ν 2
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hq_eq : 2 * Real.pi * (ν 1 * Real.cos θ + ν 2 * Real.sin θ) = q := by
    dsimp only [q, e₁, e₂]; ring
  rw [hq_eq]
  have hswap : ∀ i : Fin 6,
      ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
        (∫ s : ℝ, ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
          parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s)) =
      (∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s i * parabolicGaussKernel F κ ξ q lam s) *
        𝓕 (u i : E3 → ℂ) ν := by
    intro i
    have hpi := integrable_prod_frozenTensorXRay (lam := lam) hF hκ u i
    have hpi' : Integrable (fun p : E3 × ℝ =>
        Real.fourierChar (-inner ℝ p.1 ν) •
          (((Real.exp (-F * (lam * p.2 + κ * p.2 ^ 2)) : ℝ) : ℂ) *
            parabolicTensorVec a₁ a₂ b lam θ p.2 i *
            u i (parabolicRay a₁ a₂ b p.1 lam θ p.2))) := by
      refine hpi.mono ?_ (.of_forall fun p => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_fst.prodMk continuous_const)).neg).smul
          (by
            have hv : Continuous (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i) := by
              fin_cases i <;> (simp only [parabolicTensorVec]; fun_prop)
            have hγ : Continuous (fun p : E3 × ℝ => parabolicRay a₁ a₂ b p.1 lam θ p.2) := by
              unfold parabolicRay parabolicShift; fun_prop
            exact ((Complex.continuous_ofReal.comp
              (by fun_prop : Continuous fun p : E3 × ℝ =>
                Real.exp (-F * (lam * p.2 + κ * p.2 ^ 2)))).mul
              (hv.comp continuous_snd)).mul ((u i).continuous.comp hγ))).aestronglyMeasurable
      · rw [Circle.norm_smul]
    calc ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
            (∫ s : ℝ, ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
              parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s))
        = ∫ x : E3, ∫ s : ℝ, Real.fourierChar (-inner ℝ x ν) •
            (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
              parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s)) := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          dsimp only
          simp only [Circle.smul_def, smul_eq_mul]
          rw [integral_const_mul]
      _ = ∫ s : ℝ, ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
            (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
              parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s)) :=
          integral_integral_swap hpi'
      _ = ∫ s : ℝ, (parabolicTensorVec a₁ a₂ b lam θ s i * parabolicGaussKernel F κ ξ q lam s) *
            𝓕 (u i : E3 → ℂ) ν := by
          refine integral_congr_ae (.of_forall fun s => ?_)
          dsimp only
          have hpull : (fun x : E3 => Real.fourierChar (-inner ℝ x ν) •
              (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
                parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s))) =
              fun x : E3 =>
                (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
                  parabolicTensorVec a₁ a₂ b lam θ s i) *
                  (Real.fourierChar (-inner ℝ x ν) • u i (x + parabolicShift a₁ a₂ b lam θ s)) := by
            funext x
            simp only [parabolicRay, Circle.smul_def, smul_eq_mul]
            ring
          rw [hpull, integral_const_mul]
          have htr := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
            (volume : Measure E3) (innerₗ E3) (u i : E3 → ℂ)
            (parabolicShift a₁ a₂ b lam θ s)) ν
          change (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
              parabolicTensorVec a₁ a₂ b lam θ s i) *
            VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E3)
              ((u i : E3 → ℂ) ∘ fun x => x + parabolicShift a₁ a₂ b lam θ s) ν = _
          rw [htr]
          change (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
              parabolicTensorVec a₁ a₂ b lam θ s i) *
            (Real.fourierChar (inner ℝ (parabolicShift a₁ a₂ b lam θ s) ν) •
              𝓕 (u i : E3 → ℂ) ν) = _
          have hchar :
              ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
                (Real.fourierChar (inner ℝ (parabolicShift a₁ a₂ b lam θ s) ν) : ℂ) =
              parabolicGaussKernel F κ ξ q lam s := by
            rw [Real.fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
            unfold parabolicGaussKernel
            congr 1
            have hinn : inner ℝ (parabolicShift a₁ a₂ b lam θ s) ν =
                (lam * s + κ * s ^ 2) * ν 0 + (s * Real.cos θ) * ν 1 +
                  (s * Real.sin θ) * ν 2 := by
              unfold parabolicShift
              simp only [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left,
                conj_trivial, one_mul, mul_comm]
              rfl
            rw [hinn]
            simp only [zParam, ξ, q, e₁, e₂]
            apply Complex.ext <;> simp <;> ring
          rw [Circle.smul_def, smul_eq_mul]
          calc (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
                  parabolicTensorVec a₁ a₂ b lam θ s i) *
                ((Real.fourierChar (inner ℝ (parabolicShift a₁ a₂ b lam θ s) ν) : ℂ) *
                  𝓕 (u i : E3 → ℂ) ν)
              = (parabolicTensorVec a₁ a₂ b lam θ s i *
                  (((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
                    (Real.fourierChar (inner ℝ (parabolicShift a₁ a₂ b lam θ s) ν) : ℂ))) *
                  𝓕 (u i : E3 → ℂ) ν := by ring
            _ = (parabolicTensorVec a₁ a₂ b lam θ s i * parabolicGaussKernel F κ ξ q lam s) *
                  𝓕 (u i : E3 → ℂ) ν := by rw [hchar]
      _ = (∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s i * parabolicGaussKernel F κ ξ q lam s) *
            𝓕 (u i : E3 → ℂ) ν := integral_mul_const _ _
  have hsum_x : ∀ x : E3,
      frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x =
        ∑ i : Fin 6, ∫ s : ℝ, ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
          parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s) := by
    intro x
    unfold frozenTensorXRay
    dsimp only
    have hrew : (fun s : ℝ =>
        ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
          ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
            u i (parabolicRay a₁ a₂ b x lam θ s)) =
        fun s => ∑ i : Fin 6, ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
          parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s) := by
      funext s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    change ∫ s : ℝ, ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
        ∑ i : Fin 6, parabolicTensorVec a₁ a₂ b lam θ s i *
          u i (parabolicRay a₁ a₂ b x lam θ s) = _
    rw [hrew, integral_sum]
    intro i _
    set M := SchwartzMap.seminorm ℝ 0 0 (u i)
    refine ((integrable_weight_tensorVec (lam := lam) hF hκ i).mul_const M).mono' ?_
      (.of_forall fun s => ?_)
    · have hv : Continuous (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i) := by
        fin_cases i <;> (simp only [parabolicTensorVec]; fun_prop)
      have hγ : Continuous (fun s : ℝ => parabolicRay a₁ a₂ b x lam θ s) := by
        unfold parabolicRay parabolicShift; fun_prop
      exact ((Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun s : ℝ => Real.exp (-F * (lam * s + κ * s ^ 2)))).mul
        hv |>.mul ((u i).continuous.comp hγ)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : ‖u i (parabolicRay a₁ a₂ b x lam θ s)‖ ≤ M := by
        simpa using (u i).le_seminorm ℝ 0 0 (parabolicRay a₁ a₂ b x lam θ s)
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hcomp_int : ∀ i : Fin 6, Integrable (fun x : E3 =>
      Real.fourierChar (-inner ℝ x ν) •
        (∫ s : ℝ, ((Real.exp (-F * (lam * s + κ * s ^ 2)) : ℝ) : ℂ) *
          parabolicTensorVec a₁ a₂ b lam θ s i * u i (parabolicRay a₁ a₂ b x lam θ s))) := by
    intro i
    have h1 := (integrable_prod_frozenTensorXRay (lam := lam) hF hκ u i).integral_prod_left
    refine h1.mono ?_ (.of_forall fun x => by rw [Circle.norm_smul])
    exact (Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      h1.aestronglyMeasurable
  have hF_expand :
      𝓕 (frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i)) ν =
        ∑ i : Fin 6,
          (∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s i * parabolicGaussKernel F κ ξ q lam s) *
            𝓕 (u i : E3 → ℂ) ν := by
    change ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
        frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x = _
    simp_rw [hsum_x, Finset.smul_sum]
    rw [integral_sum _ _ fun i _ => hcomp_int i]
    refine Finset.sum_congr rfl fun i _ => hswap i
  rw [hF_expand]
  have h0 := integral_parabolicGauss_zero hF hκ ξ q lam
  have h1 := integral_parabolicGauss_one hF hκ ξ q lam
  have h2 := integral_parabolicGauss_two hF hκ ξ q lam
  have hm0 : ∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s 0 * parabolicGaussKernel F κ ξ q lam s =
      parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ 0 := by
    simp only [parabolicTensorVec, rayVec]
    rw [h2]; dsimp only [κ, q]; ring
  have hm1 : ∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s 1 * parabolicGaussKernel F κ ξ q lam s =
      parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ 1 := by
    simp only [parabolicTensorVec, rayVec]; rw [integral_const_mul, h0]; ring
  have hm2 : ∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s 2 * parabolicGaussKernel F κ ξ q lam s =
      parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ 2 := by
    simp only [parabolicTensorVec, rayVec]; rw [integral_const_mul, h0]; ring
  have hm3 : ∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s 3 * parabolicGaussKernel F κ ξ q lam s =
      parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ 3 := by
    simp only [parabolicTensorVec, rayVec]
    have hrew : (fun s : ℝ =>
        ((Real.sqrt 2 : ℝ) : ℂ) * (((lam + 2 * κ * s) * Real.cos θ : ℝ) : ℂ) *
          parabolicGaussKernel F κ ξ q lam s) =
        fun s => (((Real.sqrt 2 : ℝ) : ℂ) * (Real.cos θ : ℂ)) *
          ((((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) := by
      funext s; push_cast; ring
    dsimp only [κ]
    rw [hrew, integral_const_mul, h1]; dsimp only [q]; ring
  have hm4 : ∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s 4 * parabolicGaussKernel F κ ξ q lam s =
      parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ 4 := by
    simp only [parabolicTensorVec, rayVec]
    have hrew : (fun s : ℝ =>
        ((Real.sqrt 2 : ℝ) : ℂ) * (((lam + 2 * κ * s) * Real.sin θ : ℝ) : ℂ) *
          parabolicGaussKernel F κ ξ q lam s) =
        fun s => (((Real.sqrt 2 : ℝ) : ℂ) * (Real.sin θ : ℂ)) *
          ((((lam + 2 * κ * s : ℝ) : ℂ)) * parabolicGaussKernel F κ ξ q lam s) := by
      funext s; push_cast; ring
    dsimp only [κ]
    rw [hrew, integral_const_mul, h1]; dsimp only [q]; ring
  have hm5 : ∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s 5 * parabolicGaussKernel F κ ξ q lam s =
      parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ 5 := by
    simp only [parabolicTensorVec, rayVec]; rw [integral_const_mul, h0]; ring
  simp only [Fin.sum_univ_six, rayEval]
  rw [hm0, hm1, hm2, hm3, hm4, hm5]
  ring

/-- Fourier transform of a coordinate partial derivative of a Schwartz function:
`𝓕 (∂_k f)(ν) = i (2π ν_k) 𝓕 f(ν)`. -/
theorem fourier_coordDeriv (k : Fin 3) (f : 𝓢(E3, ℂ)) (ν : E3) :
    𝓕 (coordDeriv k (f : E3 → ℂ)) ν =
      Complex.I * ((2 * Real.pi * ν k : ℝ) : ℂ) * 𝓕 (f : E3 → ℂ) ν := by
  have hf'_norm : Integrable (fun x : E3 => ‖fderiv ℝ (f : E3 → ℂ) x‖) := by
    have h0 := SchwartzMap.integrable_pow_mul_iteratedFDeriv (volume : Measure E3) f 0 1
    refine h0.congr (.of_forall fun x => ?_)
    simp [norm_iteratedFDeriv_one]
  have hf'_cont : Continuous (fderiv ℝ (f : E3 → ℂ)) :=
    (f.smooth 2).continuous_fderiv (by norm_num)
  have hf' : Integrable (fderiv ℝ (f : E3 → ℂ)) :=
    (integrable_norm_iff hf'_cont.aestronglyMeasurable).1 hf'_norm
  have h1 := congrFun (Real.fourier_fderiv f.integrable
    ((f.smooth 1).differentiable (by norm_num)) hf') ν
  have hev := congrArg (fun T : E3 →L[ℝ] ℂ => T (EuclideanSpace.single k (1 : ℝ))) h1
  have hcomm :
      (𝓕 (fderiv ℝ (f : E3 → ℂ)) ν) (EuclideanSpace.single k (1 : ℝ)) =
        𝓕 (coordDeriv k (f : E3 → ℂ)) ν := by
    change (∫ x : E3, Real.fourierChar (-inner ℝ x ν) • fderiv ℝ (f : E3 → ℂ) x)
        (EuclideanSpace.single k (1 : ℝ)) =
      ∫ x : E3, Real.fourierChar (-inner ℝ x ν) • fderiv ℝ (f : E3 → ℂ) x
        (EuclideanSpace.single k (1 : ℝ))
    have hi : Integrable (fun x : E3 =>
        Real.fourierChar (-inner ℝ x ν) • fderiv ℝ (f : E3 → ℂ) x) := by
      refine hf'.mono ?_ (.of_forall fun x => ?_)
      · exact (Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
          hf'_cont.aestronglyMeasurable
      · have hsmul : Real.fourierChar (-inner ℝ x ν) • fderiv ℝ (f : E3 → ℂ) x =
            (Real.fourierChar (-inner ℝ x ν) : ℂ) • fderiv ℝ (f : E3 → ℂ) x := by
          ext v; rfl
        rw [hsmul, norm_smul, Circle.norm_coe, one_mul]
    have hL :=
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k (1 : ℝ))).integral_comp_comm hi
    simpa [ContinuousLinearMap.apply_apply, Circle.smul_def, Complex.real_smul] using hL.symm
  rw [← hcomm, hev]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, Complex.real_smul]
  have h_in : (innerSL ℝ) ν (EuclideanSpace.single k (1 : ℝ)) = ν k := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [h_in]
  push_cast
  ring

private lemma integrable_coordDeriv (k : Fin 3) (f : 𝓢(E3, ℂ)) :
    Integrable (coordDeriv k (f : E3 → ℂ)) := by
  have hf' : Integrable (fun x : E3 => ‖fderiv ℝ (f : E3 → ℂ) x‖) := by
    have h0 := SchwartzMap.integrable_pow_mul_iteratedFDeriv (volume : Measure E3) f 0 1
    refine h0.congr (.of_forall fun x => ?_)
    simp [norm_iteratedFDeriv_one]
  refine hf'.mono' (((f.smooth 2).continuous_fderiv (by norm_num)).clm_apply
    continuous_const).aestronglyMeasurable (.of_forall fun x => ?_)
  have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (f : E3 → ℂ) x)
    (EuclideanSpace.single k (1 : ℝ))
  simpa [coordDeriv, norm_single_E3] using h1

private lemma fourier_add_fn {f g : E3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ν : E3) :
    𝓕 (fun x => f x + g x) ν = 𝓕 f ν + 𝓕 g ν := by
  change ∫ x, Real.fourierChar (-inner ℝ x ν) • (f x + g x) = _
  simp_rw [smul_add]
  exact integral_add
    (hf.mono ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (.of_forall fun _ => by rw [Circle.norm_smul]))
    (hg.mono ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) (.of_forall fun _ => by rw [Circle.norm_smul]))

private lemma fourier_sub_fn {f g : E3 → ℂ} (hf : Integrable f) (hg : Integrable g) (ν : E3) :
    𝓕 (fun x => f x - g x) ν = 𝓕 f ν - 𝓕 g ν := by
  change ∫ x, Real.fourierChar (-inner ℝ x ν) • (f x - g x) = _
  simp_rw [smul_sub]
  exact integral_sub
    (hf.mono ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) (.of_forall fun _ => by rw [Circle.norm_smul]))
    (hg.mono ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
      hg.aestronglyMeasurable) (.of_forall fun _ => by rw [Circle.norm_smul]))

private lemma fourier_neg_fn (f : E3 → ℂ) (ν : E3) :
    𝓕 (fun x => -f x) ν = -𝓕 f ν := by
  change ∫ x, Real.fourierChar (-inner ℝ x ν) • (-f x) = _
  simp_rw [smul_neg]
  exact integral_neg _

private lemma fourier_const_mul_fn (c : ℂ) (f : E3 → ℂ) (ν : E3) :
    𝓕 (fun x => c * f x) ν = c * 𝓕 f ν := by
  change ∫ x, Real.fourierChar (-inner ℝ x ν) • (c * f x) = _
  have hrew : (fun x : E3 => Real.fourierChar (-inner ℝ x ν) • (c * f x)) =
      fun x => c * (Real.fourierChar (-inner ℝ x ν) • f x) := by
    funext x; simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hrew, integral_const_mul]
  rfl

private lemma fourier_div_const_fn (c : ℂ) (f : E3 → ℂ) (ν : E3) :
    𝓕 (fun x => f x / c) ν = 𝓕 f ν / c := by
  have hrew : (fun x => f x / c) = fun x => c⁻¹ * f x := by funext x; ring
  rw [hrew, fourier_const_mul_fn]
  ring

/-- **Exact Fourier multiplier formula for `divScatCurvedOp`**:
`𝓕 (div_F^{curv} u)_j(ν) = divScatCurved F a₁ a₂ b (2π ν₀) (2π ν₁) (2π ν₂) (𝓕 u(ν)) j`. -/
theorem fourier_divScatCurvedOp (F a₁ a₂ b : ℝ) (u : Fin 6 → 𝓢(E3, ℂ)) (j : Fin 3) (ν : E3) :
    𝓕 (divScatCurvedOp F a₁ a₂ b (fun i => u i) j) ν =
      divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν) j := by
  set s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  have hzb : starRingEnd ℂ (zParam F (2 * Real.pi * ν 0)) =
      (F : ℂ) + Complex.I * ((2 * Real.pi * ν 0 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [zParam]
  have hiu : ∀ i : Fin 6, Integrable (u i : E3 → ℂ) := fun i => (u i).integrable
  have hid : ∀ (k : Fin 3) (i : Fin 6), Integrable (coordDeriv k (u i : E3 → ℂ)) :=
    fun k i => integrable_coordDeriv k (u i)
  fin_cases j
  · have ht0 : Integrable (fun x => -(coordDeriv 0 (u 0 : E3 → ℂ) x + (F : ℂ) * u 0 x)) :=
      ((hid 0 0).add ((hiu 0).const_mul _)).neg
    have ht1 : Integrable (fun x => 2 * (a₁ : ℂ) * u 1 x) := (hiu 1).const_mul _
    have ht2 : Integrable (fun x => 2 * (a₂ : ℂ) * u 2 x) := (hiu 2).const_mul _
    have ht3 : Integrable (fun x => coordDeriv 1 (u 3 : E3 → ℂ) x / s2) := (hid 1 3).div_const _
    have ht4 : Integrable (fun x => coordDeriv 2 (u 4 : E3 → ℂ) x / s2) := (hid 2 4).div_const _
    have ht5 : Integrable (fun x => 2 * s2 * (b : ℂ) * u 5 x) := (hiu 5).const_mul _
    have hs1 : Integrable (fun x =>
        -(coordDeriv 0 (u 0 : E3 → ℂ) x + (F : ℂ) * u 0 x) + 2 * (a₁ : ℂ) * u 1 x) := ht0.add ht1
    have hs2 : Integrable (fun x =>
        -(coordDeriv 0 (u 0 : E3 → ℂ) x + (F : ℂ) * u 0 x) + 2 * (a₁ : ℂ) * u 1 x +
          2 * (a₂ : ℂ) * u 2 x) := hs1.add ht2
    have hs3 : Integrable (fun x =>
        -(coordDeriv 0 (u 0 : E3 → ℂ) x + (F : ℂ) * u 0 x) + 2 * (a₁ : ℂ) * u 1 x +
          2 * (a₂ : ℂ) * u 2 x - coordDeriv 1 (u 3 : E3 → ℂ) x / s2) := hs2.sub ht3
    have hs4 : Integrable (fun x =>
        -(coordDeriv 0 (u 0 : E3 → ℂ) x + (F : ℂ) * u 0 x) + 2 * (a₁ : ℂ) * u 1 x +
          2 * (a₂ : ℂ) * u 2 x - coordDeriv 1 (u 3 : E3 → ℂ) x / s2 -
          coordDeriv 2 (u 4 : E3 → ℂ) x / s2) := hs3.sub ht4
    change 𝓕 (fun x =>
        (-(coordDeriv 0 (u 0 : E3 → ℂ) x + (F : ℂ) * u 0 x) +
          2 * (a₁ : ℂ) * u 1 x + 2 * (a₂ : ℂ) * u 2 x -
          coordDeriv 1 (u 3 : E3 → ℂ) x / s2 - coordDeriv 2 (u 4 : E3 → ℂ) x / s2) +
        2 * s2 * (b : ℂ) * u 5 x) ν = _
    rw [fourier_add_fn hs4 ht5, fourier_sub_fn hs3 ht4, fourier_sub_fn hs2 ht3,
      fourier_add_fn hs1 ht2, fourier_add_fn ht0 ht1,
      fourier_neg_fn, fourier_add_fn (hid 0 0) ((hiu 0).const_mul _),
      fourier_const_mul_fn, fourier_const_mul_fn, fourier_const_mul_fn, fourier_const_mul_fn,
      fourier_div_const_fn, fourier_div_const_fn,
      fourier_coordDeriv, fourier_coordDeriv, fourier_coordDeriv]
    simp only [divScatCurved, hzb, s2]; ring
  · have ht1 : Integrable (fun x => -coordDeriv 1 (u 1 : E3 → ℂ) x) := (hid 1 1).neg
    have ht2 : Integrable (fun x =>
        (coordDeriv 0 (u 3 : E3 → ℂ) x + (F : ℂ) * u 3 x) / s2) :=
      ((hid 0 3).add ((hiu 3).const_mul _)).div_const _
    have ht3 : Integrable (fun x => coordDeriv 2 (u 5 : E3 → ℂ) x / s2) := (hid 2 5).div_const _
    have hs1 : Integrable (fun x =>
        -coordDeriv 1 (u 1 : E3 → ℂ) x -
          (coordDeriv 0 (u 3 : E3 → ℂ) x + (F : ℂ) * u 3 x) / s2) := ht1.sub ht2
    change 𝓕 (fun x =>
        (-coordDeriv 1 (u 1 : E3 → ℂ) x -
          (coordDeriv 0 (u 3 : E3 → ℂ) x + (F : ℂ) * u 3 x) / s2) -
        coordDeriv 2 (u 5 : E3 → ℂ) x / s2) ν = _
    rw [fourier_sub_fn hs1 ht3, fourier_sub_fn ht1 ht2,
      fourier_neg_fn, fourier_div_const_fn, fourier_div_const_fn,
      fourier_add_fn (hid 0 3) ((hiu 3).const_mul _), fourier_const_mul_fn,
      fourier_coordDeriv, fourier_coordDeriv, fourier_coordDeriv]
    simp only [divScatCurved, hzb, s2]; ring
  · have ht1 : Integrable (fun x => -coordDeriv 2 (u 2 : E3 → ℂ) x) := (hid 2 2).neg
    have ht2 : Integrable (fun x =>
        (coordDeriv 0 (u 4 : E3 → ℂ) x + (F : ℂ) * u 4 x) / s2) :=
      ((hid 0 4).add ((hiu 4).const_mul _)).div_const _
    have ht3 : Integrable (fun x => coordDeriv 1 (u 5 : E3 → ℂ) x / s2) := (hid 1 5).div_const _
    have hs1 : Integrable (fun x =>
        -coordDeriv 2 (u 2 : E3 → ℂ) x -
          (coordDeriv 0 (u 4 : E3 → ℂ) x + (F : ℂ) * u 4 x) / s2) := ht1.sub ht2
    change 𝓕 (fun x =>
        (-coordDeriv 2 (u 2 : E3 → ℂ) x -
          (coordDeriv 0 (u 4 : E3 → ℂ) x + (F : ℂ) * u 4 x) / s2) -
        coordDeriv 1 (u 5 : E3 → ℂ) x / s2) ν = _
    rw [fourier_sub_fn hs1 ht3, fourier_sub_fn ht1 ht2,
      fourier_neg_fn, fourier_div_const_fn, fourier_div_const_fn,
      fourier_add_fn (hid 0 4) ((hiu 4).const_mul _), fourier_const_mul_fn,
      fourier_coordDeriv, fourier_coordDeriv, fourier_coordDeriv]
    simp only [divScatCurved, hzb, s2]; ring

/-! ## Section 4: Exact Compact-`χ` Plancherel Coercivity & Solenoidal Injectivity -/

/-- Weighted `H^{-1/2}_F` norm squared of a 6-component symmetric 2-tensor field. -/
def halfSobolevNormSq6 (F : ℝ) (u : Fin 6 → E3 → ℂ) : ℝ :=
  ∫ ν : E3,
    (1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
        (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)) *
      normSq6 (fun i => 𝓕 (u i) ν)

/-- Weighted `H^{-3/2}_F` norm squared of a 3-component divergence field. -/
def negThreeHalfSobolevNormSq3 (F : ℝ) (w : Fin 3 → E3 → ℂ) : ℝ :=
  ∫ ν : E3,
    (1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
        (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 3) *
      normSq3 (fun j => 𝓕 (w j) ν)

/-- Concrete physical-space compact-cutoff squared normal form
`∫_ℝ χ(λ)² ∫_0^{2π} ∫_{ℝ³} |I_F u(x; λ, θ)|² dx dθ dλ`. -/
def frozenNormalForm (F a₁ a₂ b : ℝ) (χ : ℝ → ℝ) (u : Fin 6 → E3 → ℂ) : ℝ :=
  ∫ lam : ℝ, χ lam ^ 2 *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ u x‖ ^ 2

private lemma integrable_normSq6_fourier (u : Fin 6 → 𝓢(E3, ℂ)) :
    Integrable (fun ν : E3 => normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
  unfold normSq6
  have hi : ∀ i : Fin 6, Integrable (fun ν : E3 => ‖𝓕 (u i : E3 → ℂ) ν‖ ^ 2) := fun i =>
    (memLp_two_fourier (u i).integrable ((u i).memLp 2)).integrable_norm_pow two_ne_zero
  exact (((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)).add (hi 4)).add (hi 5)

private lemma continuous_halfSobolev6_integrand {F : ℝ} (hF : 0 < F) (u : Fin 6 → 𝓢(E3, ℂ)) :
    Continuous (fun ν : E3 =>
      (1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
          (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)) *
        normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
  have hF_cont : ∀ i : Fin 6, Continuous (fun ν : E3 => 𝓕 (u i : E3 → ℂ) ν) := fun i =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (u i).integrable
  have h6 : Continuous (fun ν : E3 => normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    unfold normSq6
    exact (((((hF_cont 0).norm.pow 2).add ((hF_cont 1).norm.pow 2)).add
      ((hF_cont 2).norm.pow 2)).add ((hF_cont 3).norm.pow 2)).add
      ((hF_cont 4).norm.pow 2) |>.add ((hF_cont 5).norm.pow 2)
  have hR_c : Continuous (fun ν : E3 => Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
      (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)) := by
    have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
    have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)
    have h2 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    fun_prop
  have hR_ne : ∀ ν : E3, Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
      (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ≠ 0 := fun ν => by
    have hpos : 0 < F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
        (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2 := by positivity
    exact (Real.sqrt_pos.2 hpos).ne'
  exact (continuous_const.div hR_c hR_ne).mul h6

private lemma integrable_halfSobolev6 {F : ℝ} (hF : 0 < F) (u : Fin 6 → 𝓢(E3, ℂ)) :
    Integrable (fun ν : E3 =>
      (1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
          (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)) *
        normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
  refine ((integrable_normSq6_fourier u).const_mul (1 / F)).mono'
    (continuous_halfSobolev6_integrand hF u).aestronglyMeasurable (.of_forall fun ν => ?_)
  have hR : F ≤ Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
      (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) := by
    calc F = Real.sqrt (F ^ 2) := (Real.sqrt_sq hF.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by
        have h0 := sq_nonneg (2 * Real.pi * ν 0)
        have h1 := sq_nonneg (2 * Real.pi * ν 1)
        have h2 := sq_nonneg (2 * Real.pi * ν 2)
        linarith)
  have hRp : 0 < Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
      (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) := lt_of_lt_of_le hF hR
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (normSq6_nonneg _))]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hF hR) (normSq6_nonneg _)

/-- Standalone bound for `∑ ‖rayVec i‖²` against `(|q|/‖z‖)⁴`, `(|q|/‖z‖)²`, and `(κ_max/F)²`. -/
private lemma rayVec_sum_sq_le {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (a₁ a₂ b ξ e₁ e₂ θ : ℝ)
    (hbend : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    ∑ i : Fin 6, ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ ^ 2 ≤
      2 * (|e₁ * Real.cos θ + e₂ * Real.sin θ| / ‖zParam F ξ‖) ^ 4 +
        4 * (|e₁ * Real.cos θ + e₂ * Real.sin θ| / ‖zParam F ξ‖) ^ 2 +
        (8 * (κ_max / F) ^ 2 + 4) := by
  set z := zParam F ξ
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hz : F ≤ ‖z‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖z‖ := lt_of_lt_of_le hF hz
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hbend.1
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hv0 : ‖-((q : ℂ) / z) ^ 2 + 2 * (κ : ℂ) / z‖ ^ 2 ≤
      2 * (|q| / ‖z‖) ^ 4 + 8 * (κ_max / F) ^ 2 := by
    have htri : ‖-((q : ℂ) / z) ^ 2 + 2 * (κ : ℂ) / z‖ ≤
        (|q| / ‖z‖) ^ 2 + 2 * κ_max / F := by
      calc ‖-((q : ℂ) / z) ^ 2 + 2 * (κ : ℂ) / z‖
          ≤ ‖-((q : ℂ) / z) ^ 2‖ + ‖2 * (κ : ℂ) / z‖ := norm_add_le _ _
        _ = (|q| / ‖z‖) ^ 2 + 2 * κ / ‖z‖ := by
            rw [norm_neg, norm_pow, norm_div, norm_div, norm_mul, hnorm2,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg hκp.le]
        _ ≤ (|q| / ‖z‖) ^ 2 + 2 * κ_max / F := by
            have hκmax_nn : 0 ≤ 2 * κ_max := by linarith [hbend.2]
            have hdiv : 2 * κ / ‖z‖ ≤ 2 * κ_max / F :=
              div_le_div₀ hκmax_nn (by linarith [hbend.2]) hF hz
            linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : ((|q| / ‖z‖) ^ 2 + 2 * κ_max / F) ^ 2 ≤
        2 * (|q| / ‖z‖) ^ 4 + 8 * (κ_max / F) ^ 2 := by
      have hsq_eq : (2 * κ_max / F) ^ 2 = 4 * (κ_max / F) ^ 2 := by ring
      nlinarith [sq_nonneg ((|q| / ‖z‖) ^ 2 - 2 * κ_max / F), hsq_eq]
    exact hsq.trans h2
  have hv1 : ‖((Real.cos θ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : Real.cos θ ^ 2 ≤ 1 := by
      rw [← sq_abs]; have := Real.abs_cos_le_one θ; nlinarith [abs_nonneg (Real.cos θ)]
    nlinarith [sq_nonneg (Real.cos θ)]
  have hv2 : ‖((Real.sin θ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : Real.sin θ ^ 2 ≤ 1 := by
      rw [← sq_abs]; have := Real.abs_sin_le_one θ; nlinarith [abs_nonneg (Real.sin θ)]
    nlinarith [sq_nonneg (Real.sin θ)]
  have hv3 : ‖((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) * (Complex.I * (q : ℂ) / z))‖ ^ 2 ≤
      2 * (|q| / ‖z‖) ^ 2 := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hc : |Real.cos θ| ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one θ; nlinarith [abs_nonneg (Real.cos θ)]
    calc 2 * (|Real.cos θ| ^ 2 * (|q| / ‖z‖) ^ 2)
        ≤ 2 * (1 * (|q| / ‖z‖) ^ 2) := by gcongr
      _ = 2 * (|q| / ‖z‖) ^ 2 := by ring
  have hv4 : ‖((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin θ : ℂ) * (Complex.I * (q : ℂ) / z))‖ ^ 2 ≤
      2 * (|q| / ‖z‖) ^ 2 := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hs : |Real.sin θ| ^ 2 ≤ 1 := by
      have := Real.abs_sin_le_one θ; nlinarith [abs_nonneg (Real.sin θ)]
    calc 2 * (|Real.sin θ| ^ 2 * (|q| / ‖z‖) ^ 2)
        ≤ 2 * (1 * (|q| / ‖z‖) ^ 2) := by gcongr
      _ = 2 * (|q| / ‖z‖) ^ 2 := by ring
  have hv5 : ‖((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ * Real.sin θ : ℝ) : ℂ)‖ ^ 2 ≤ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), abs_mul, mul_pow]
    have hc : |Real.cos θ| ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one θ; nlinarith [abs_nonneg (Real.cos θ)]
    have hs : |Real.sin θ| ^ 2 ≤ 1 := by
      have := Real.abs_sin_le_one θ; nlinarith [abs_nonneg (Real.sin θ)]
    nlinarith [sq_nonneg |Real.cos θ|, sq_nonneg |Real.sin θ|]
  simp only [Fin.sum_univ_six, rayVec]
  change ‖-((q : ℂ) / z) ^ 2 + 2 * (κ : ℂ) / z‖ ^ 2 +
      ‖((Real.cos θ ^ 2 : ℝ) : ℂ)‖ ^ 2 + ‖((Real.sin θ ^ 2 : ℝ) : ℂ)‖ ^ 2 +
      ‖((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) * (Complex.I * (q : ℂ) / z))‖ ^ 2 +
      ‖((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin θ : ℂ) * (Complex.I * (q : ℂ) / z))‖ ^ 2 +
      ‖((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos θ * Real.sin θ : ℝ) : ℂ)‖ ^ 2 ≤ _
  linarith only [hv0, hv1, hv2, hv3, hv4, hv5]

private lemma rayEval_norm_sq_le {F κ_min κ_max : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min)
    (a₁ a₂ b ξ e₁ e₂ θ : ℝ)
    (hbend : κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (u : Fin 6 → ℂ) :
    (1 / ‖zParam F ξ‖) *
      Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
      ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2 ≤
    (6 / F) * ((2 * κ_max / F + 2 * κ_max / F) ^ 2 + 8 +
        16 * κ_max / F + 4 * (κ_max / F) ^ 2 + 1) * normSq6 u := by
  set z := zParam F ξ
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  set t := q ^ 2 / (2 * κ * ‖z‖ ^ 2)
  have hz : F ≤ ‖z‖ := le_norm_zParam hF ξ
  have hzp : 0 < ‖z‖ := lt_of_lt_of_le hF hz
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hbend.1
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκp hbend.2
  have ht0 : 0 ≤ t := by positivity
  have hexp1 : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-x) ≤ 1 := fun x hx => by
    have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos x)).2 (by linarith)
  have hexp2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 * Real.exp (-x) ≤ 2 := fun x hx => by
    have h1 : x ^ 2 / 2 ≤ Real.exp x := by
      have := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos x)).2 (by linarith)
  have hqz : (|q| / ‖z‖) ^ 2 * Real.exp (-(F * t)) ≤ 2 * κ_max / F := by
    have h1 : (|q| / ‖z‖) ^ 2 = (2 * κ / F) * (F * t) := by
      dsimp only [t]; rw [div_pow, sq_abs]; field_simp [hF.ne', hκp.ne', hzp.ne']
    rw [h1, mul_assoc]
    have h2 := hexp1 (F * t) (by positivity)
    calc (2 * κ / F) * ((F * t) * Real.exp (-(F * t)))
        ≤ (2 * κ / F) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * κ / F := mul_one _
      _ ≤ 2 * κ_max / F := by gcongr; exact hbend.2
  have hqz4 : (|q| / ‖z‖) ^ 4 * Real.exp (-(F * t)) ≤ 2 * (2 * κ_max / F) ^ 2 := by
    have h1 : (|q| / ‖z‖) ^ 4 = (2 * κ / F) ^ 2 * (F * t) ^ 2 := by
      have hq4 : |q| ^ 4 = (q ^ 2) ^ 2 := by
        have := sq_abs q
        calc |q| ^ 4 = (|q| ^ 2) ^ 2 := by ring
          _ = (q ^ 2) ^ 2 := by rw [this]
      dsimp only [t]; rw [div_pow, hq4]; field_simp [hF.ne', hκp.ne', hzp.ne']
    rw [h1, mul_assoc]
    have h2 := hexp2 (F * t) (by positivity)
    calc (2 * κ / F) ^ 2 * ((F * t) ^ 2 * Real.exp (-(F * t)))
        ≤ (2 * κ / F) ^ 2 * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * (2 * κ_max / F) ^ 2 := by
          have : 2 * κ / F ≤ 2 * κ_max / F := by gcongr; exact hbend.2
          have := pow_le_pow_left₀ (by positivity) this 2
          linarith
  have hE1 : Real.exp (-(F * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hray_cs : ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2 ≤
      (∑ i : Fin 6, ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ ^ 2) * normSq6 u := by
    have h1 : ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ≤
        ∑ i : Fin 6, ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ * ‖u i‖ := by
      unfold rayEval
      have hrew : rayVec F a₁ a₂ b ξ e₁ e₂ θ 0 * u 0 + rayVec F a₁ a₂ b ξ e₁ e₂ θ 1 * u 1 +
          rayVec F a₁ a₂ b ξ e₁ e₂ θ 2 * u 2 + rayVec F a₁ a₂ b ξ e₁ e₂ θ 3 * u 3 +
          rayVec F a₁ a₂ b ξ e₁ e₂ θ 4 * u 4 + rayVec F a₁ a₂ b ξ e₁ e₂ θ 5 * u 5 =
          ∑ i : Fin 6, rayVec F a₁ a₂ b ξ e₁ e₂ θ i * u i := by
        simp [Fin.sum_univ_six]
      rw [hrew]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 6 => ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖) (fun i : Fin 6 => ‖u i‖)
    have hu6 : ∑ i : Fin 6, ‖u i‖ ^ 2 = normSq6 u := by simp [normSq6, Fin.sum_univ_six]
    rw [hu6] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  have hsum6 := rayVec_sum_sq_le hF hκmin a₁ a₂ b ξ e₁ e₂ θ hbend
  have hmulE := mul_le_mul_of_nonneg_left hsum6 (Real.exp_pos (-(F * t))).le
  have hterm3 : (8 * (κ_max / F) ^ 2 + 4) * Real.exp (-(F * t)) ≤ 8 * (κ_max / F) ^ 2 + 4 :=
    mul_le_of_le_one_right (by positivity) hE1
  set r := κ_max / F
  have hstep : Real.exp (-(F * t)) * (∑ i : Fin 6, ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ ^ 2) ≤
      2 * (2 * (2 * r) ^ 2) + 4 * (2 * r) + (8 * r ^ 2 + 4) := by
    have h1 : Real.exp (-(F * t)) *
        (2 * (|q| / ‖z‖) ^ 4 + 4 * (|q| / ‖z‖) ^ 2 + (8 * r ^ 2 + 4)) =
        2 * ((|q| / ‖z‖) ^ 4 * Real.exp (-(F * t))) +
          4 * ((|q| / ‖z‖) ^ 2 * Real.exp (-(F * t))) +
          (8 * r ^ 2 + 4) * Real.exp (-(F * t)) := by ring
    have hqz' : (|q| / ‖z‖) ^ 2 * Real.exp (-(F * t)) ≤ 2 * r := by
      simpa [r, mul_div_assoc] using hqz
    have hqz4' : (|q| / ‖z‖) ^ 4 * Real.exp (-(F * t)) ≤ 2 * (2 * r) ^ 2 := by
      simpa [r, mul_div_assoc] using hqz4
    linarith only [hmulE, h1, hqz', hqz4', hterm3]
  have hpoly : 2 * (2 * (2 * r) ^ 2) + 4 * (2 * r) + (8 * r ^ 2 + 4) ≤
      6 * ((2 * r + 2 * r) ^ 2 + 8 + 16 * r + 4 * r ^ 2 + 1) := by
    have hr0 : 0 ≤ r := by positivity
    nlinarith [sq_nonneg r]
  have hvec_bound :
      Real.exp (-(F * t)) * (∑ i : Fin 6, ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ ^ 2) ≤
        6 * ((2 * κ_max / F + 2 * κ_max / F) ^ 2 + 8 +
          16 * κ_max / F + 4 * (κ_max / F) ^ 2 + 1) := by
    have hrew_rhs :
        6 * ((2 * κ_max / F + 2 * κ_max / F) ^ 2 + 8 +
          16 * κ_max / F + 4 * (κ_max / F) ^ 2 + 1) =
        6 * ((2 * r + 2 * r) ^ 2 + 8 + 16 * r + 4 * r ^ 2 + 1) := by
      dsimp only [r]; ring
    rw [hrew_rhs]
    exact hstep.trans hpoly
  have hexp_eq : -(F * q ^ 2) / (2 * κ * ‖z‖ ^ 2) = -(F * t) := by
    dsimp only [t]; ring
  have h1z : 1 / ‖z‖ ≤ 1 / F := one_div_le_one_div_of_le hF hz
  calc (1 / ‖z‖) * Real.exp (-(F * q ^ 2) / (2 * κ * ‖z‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2
      = (1 / ‖z‖) * (Real.exp (-(F * t)) * ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ^ 2) := by
        rw [hexp_eq, mul_assoc]
    _ ≤ (1 / ‖z‖) * ((Real.exp (-(F * t)) *
          (∑ i : Fin 6, ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ ^ 2)) * normSq6 u) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hray_cs (Real.exp_pos _).le
    _ = ((1 / ‖z‖) * (Real.exp (-(F * t)) *
          (∑ i : Fin 6, ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ ^ 2))) * normSq6 u := by ring
    _ ≤ ((1 / F) * (6 * ((2 * κ_max / F + 2 * κ_max / F) ^ 2 + 8 +
          16 * κ_max / F + 4 * (κ_max / F) ^ 2 + 1))) * normSq6 u := by
        refine mul_le_mul_of_nonneg_right ?_ (normSq6_nonneg u)
        exact mul_le_mul h1z hvec_bound (mul_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring

private lemma integrable_prod_scatNormal {F κ_min κ_max a₁ a₂ b : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    Integrable (fun p : E3 × ℝ =>
      (1 / ‖zParam F (2 * Real.pi * p.1 0)‖) *
        Real.exp (-(F * (2 * Real.pi * p.1 1 * Real.cos p.2 +
            2 * Real.pi * p.1 2 * Real.sin p.2) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos p.2) (Real.sin p.2) *
            ‖zParam F (2 * Real.pi * p.1 0)‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b (2 * Real.pi * p.1 0) (2 * Real.pi * p.1 1) (2 * Real.pi * p.1 2)
          p.2 (fun i => 𝓕 (u i : E3 → ℂ) p.1)‖ ^ 2)
      ((volume : Measure E3).prod
        ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))) := by
  set M_sym : ℝ := (6 / F) * ((2 * κ_max / F + 2 * κ_max / F) ^ 2 + 8 +
    16 * κ_max / F + 4 * (κ_max / F) ^ 2 + 1)
  have hcont := continuous_scatNormalIntegrand_comp hF hκmin (fun θ => (hbend θ).1)
    continuous_fst continuous_snd u
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmaj : Integrable (fun p : E3 × ℝ =>
      M_sym * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) p.1))
      ((volume : Measure E3).prod
        ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))) :=
    ((integrable_normSq6_fourier u).const_mul M_sym).comp_fst
      ((volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi)))
  refine hmaj.mono' hcont.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact rayEval_norm_sq_le hF hκmin a₁ a₂ b
    (2 * Real.pi * p.1 0) (2 * Real.pi * p.1 1) (2 * Real.pi * p.1 2) p.2 (hbend p.2) _

/-- **Exact zero-error compact-`χ` Plancherel lower bound**:
for any continuous slope cutoff `χ` supported in `[-S, S]` and any strictly convex bend
`κ_min ≤ κ(θ) ≤ κ_max`, the physical-space squared normal form `frozenNormalForm` dominates
`(π / κ_max) * (∫ χ²) * ∫ scatNormalQuad(2π ν; 𝓕 u(ν)) dν` with ZERO Gaussian perturbation error. -/
theorem frozenNormalForm_ge_scatNormalQuad {F κ_min κ_max a₁ a₂ b S : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_supp : ∀ lam : ℝ, S < |lam| → χ lam = 0)
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    (Real.pi / κ_max) * (∫ lam : ℝ, χ lam ^ 2) *
      ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
        (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) ≤
      frozenNormalForm F a₁ a₂ b χ (fun i => u i) := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin ((hbend 0).1.trans (hbend 0).2)
  have hχ_int : Integrable (fun lam : ℝ => χ lam ^ 2) := by
    have hcs : HasCompactSupport (fun lam : ℝ => χ lam ^ 2) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -S) (b := S)) fun lam hlam => ?_
      have hgt : S < |lam| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam
        rcases hlam with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hχ_supp lam hgt]
    exact (hχ_cont.pow 2).integrable_of_hasCompactSupport hcs
  have hplanch : ∀ (lam θ : ℝ),
      ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2 =
        ∫ ν : E3,
          (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖)) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 := by
    intro lam θ
    have hκθ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) :=
      lt_of_lt_of_le hκmin (hbend θ).1
    rw [← integral_norm_sq_fourier_eq (integrable_frozenTensorXRay (lam := lam) hF hκθ u)
      (memLp_two_frozenTensorXRay (lam := lam) hF hκθ u)]
    refine integral_congr_ae (.of_forall fun ν => ?_)
    dsimp only
    rw [fourier_frozenTensorXRay (lam := lam) hF hκθ u ν, norm_mul, mul_pow,
      norm_sq_parabolicGaussFactor hF hκθ]
    have hq : 2 * Real.pi * (ν 1 * Real.cos θ + ν 2 * Real.sin θ) =
        2 * Real.pi * ν 1 * Real.cos θ + 2 * Real.pi * ν 2 * Real.sin θ := by ring
    rw [hq]
  set M_sym : ℝ := (6 / F) * ((2 * κ_max / F + 2 * κ_max / F) ^ 2 + 8 +
    16 * κ_max / F + 4 * (κ_max / F) ^ 2 + 1)
  have hslice_int : ∀ θ : ℝ, Integrable (fun ν : E3 =>
      (1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
        Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
            2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
            ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
          (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) := by
    intro θ
    have hcont := continuous_scatNormalIntegrand_comp hF hκmin (fun t => (hbend t).1)
      continuous_id (continuous_const (y := θ)) u
    refine ((integrable_normSq6_fourier u).const_mul M_sym).mono' hcont.aestronglyMeasurable
      (.of_forall fun ν => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact rayEval_norm_sq_le hF hκmin a₁ a₂ b
      (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ (hbend θ) _
  have hprod_νθ := integrable_prod_scatNormal hF hκmin hbend u
  have hθ_upper : ∀ (lam θ : ℝ),
      ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2 ≤
        (Real.pi / κ_min) * Real.exp (F * lam ^ 2 / (2 * κ_min)) *
          (M_sym * ∫ ν : E3, normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    intro lam θ
    rw [hplanch lam θ]
    have hκθ := (hbend θ).1
    have hκθp : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := lt_of_lt_of_le hκmin hκθ
    calc _ ≤ ∫ ν : E3, ((Real.pi / κ_min) * Real.exp (F * lam ^ 2 / (2 * κ_min))) *
              (M_sym * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
          refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
            (((integrable_normSq6_fourier u).const_mul M_sym).const_mul _)
            (.of_forall fun ν => ?_)
          have hr := rayEval_norm_sq_le hF hκmin a₁ a₂ b
            (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ (hbend θ)
            (fun i => 𝓕 (u i : E3 → ℂ) ν)
          have hpi_le : Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤
              Real.pi / κ_min := div_le_div_of_nonneg_left Real.pi_pos.le hκmin hκθ
          have hexp_le :
              Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) ≤
              Real.exp (F * lam ^ 2 / (2 * κ_min)) :=
            Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by linarith))
          have hrew :
              (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                  ‖zParam F (2 * Real.pi * ν 0)‖)) *
                Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                    2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
                  (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                    ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
                Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
                ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
                  θ (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 =
              ((Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
                Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) *
                ((1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
                  Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                      2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
                    (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                      ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
                  ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
                    θ (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) := by ring
          dsimp only
          rw [hrew]
          exact mul_le_mul (mul_le_mul hpi_le hexp_le (Real.exp_pos _).le (by positivity))
            hr (by positivity) (by positivity)
      _ = (Real.pi / κ_min) * Real.exp (F * lam ^ 2 / (2 * κ_min)) *
            (M_sym * ∫ ν : E3, normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
          rw [integral_const_mul, integral_const_mul]
  have hθ_int_R : ∀ lam : ℝ, IntervalIntegrable (fun θ : ℝ =>
      ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2)
      volume 0 (2 * Real.pi) := by
    intro lam
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have hdom : IntegrableOn (fun _ : ℝ =>
        (Real.pi / κ_min) * Real.exp (F * lam ^ 2 / (2 * κ_min)) *
          (M_sym * ∫ ν : E3, normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)))
        (Set.Ioc 0 (2 * Real.pi)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmeas : StronglyMeasurable (fun θ : ℝ =>
        ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) := by
      have hEq : (fun θ : ℝ =>
          ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) =
          fun θ : ℝ => ∫ ν : E3,
            (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖)) *
              Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                  2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                  ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
              Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
              ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
                (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 := funext (hplanch lam)
      rw [hEq]
      exact (continuous_planchIntegrand_comp hF hκmin (fun t => (hbend t).1)
        (continuous_const (y := lam)) continuous_snd continuous_fst
        u).stronglyMeasurable.integral_prod_right
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hθ_upper lam θ
  have hlam_lower : ∀ lam : ℝ,
      (Real.pi / κ_max) *
        ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2 := by
    intro lam
    have hswap := integral_integral_swap (f := fun (ν : E3) (θ : ℝ) =>
      (1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
        Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
            2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
            ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
        ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          θ (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) hprod_νθ
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hlhs_eq :
        ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ν : E3,
          (1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 := by
      simp_rw [scatNormalQuad, intervalIntegral.integral_of_le h2pi_nn]
      exact hswap
    rw [hlhs_eq, ← intervalIntegral.integral_const_mul]
    have hL_int : IntervalIntegrable (fun θ : ℝ =>
        (Real.pi / κ_max) * ∫ ν : E3,
          (1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi_nn]
      exact hprod_νθ.integral_prod_right.const_mul _
    refine intervalIntegral.integral_mono_on h2pi_nn hL_int (hθ_int_R lam) fun θ _ => ?_
    rw [hplanch lam θ, ← integral_const_mul]
    have hκθp : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) :=
      lt_of_lt_of_le hκmin (hbend θ).1
    have hpi_ge : Real.pi / κ_max ≤ Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hκθp (hbend θ).2
    have hexp_ge : 1 ≤ Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) :=
      Real.one_le_exp (by positivity)
    have hRν_int : Integrable (fun ν : E3 =>
        (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
            ‖zParam F (2 * Real.pi * ν 0)‖)) *
          Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
              2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
          Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
          ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
            (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) := by
      have hrew : (fun ν : E3 =>
          (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖)) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) =
          fun ν => ((Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
            Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) *
            ((1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
              Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                  2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                  ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
              ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
                (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) := by funext ν; ring
      rw [hrew]
      exact (hslice_int θ).const_mul _
    refine integral_mono ((hslice_int θ).const_mul _) hRν_int fun ν => ?_
    have hrew :
        (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
            ‖zParam F (2 * Real.pi * ν 0)‖)) *
          Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
              2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
          Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
          ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
            (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 =
        ((Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
          Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) *
          ((1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) := by ring
    rw [hrew]
    have hcoeff : Real.pi / κ_max ≤
        (Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
          Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
      calc Real.pi / κ_max
          ≤ Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := hpi_ge
        _ = (Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  set Q_int := ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
    (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)
  have hRHS_int : Integrable (fun lam : ℝ => χ lam ^ 2 *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) := by
    set C_lam : ℝ := (2 * Real.pi) * ((Real.pi / κ_min) *
      Real.exp (F * S ^ 2 / (2 * κ_min)) *
      (M_sym * ∫ ν : E3, normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)))
    have hmeas : StronglyMeasurable (fun lam : ℝ => χ lam ^ 2 *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) := by
      refine (hχ_cont.pow 2).stronglyMeasurable.mul ?_
      have hEq : (fun lam : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) =
          fun lam : ℝ => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ ν : E3,
            (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖)) *
              Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                  2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                  ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
              Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
              ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
                (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 := by
        funext lam
        rw [intervalIntegral.integral_of_le (by positivity)]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => hplanch lam θ
      rw [hEq]
      exact ((continuous_planchIntegrand_comp hF hκmin (fun t => (hbend t).1)
        (continuous_fst.comp continuous_fst) continuous_snd
        (continuous_snd.comp continuous_fst)
        u).stronglyMeasurable.integral_prod_right).integral_prod_right
    refine (hχ_int.mul_const C_lam).mono' hmeas.aestronglyMeasurable (.of_forall fun lam => ?_)
    have hnn_int : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
        integral_nonneg fun x => sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnn_int)]
    by_cases hlam : S < |lam|
    · simp [hχ_supp lam hlam]
    · push Not at hlam
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hlam2 : lam ^ 2 ≤ S ^ 2 := by
        rw [← sq_abs lam]; exact pow_le_pow_left₀ (abs_nonneg _) hlam 2
      have hexp_le : Real.exp (F * lam ^ 2 / (2 * κ_min)) ≤ Real.exp (F * S ^ 2 / (2 * κ_min)) :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlam2 hF.le)
          (by positivity))
      have hbound_int := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (hθ_int_R lam) intervalIntegrable_const fun θ _ =>
          (hθ_upper lam θ).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (mul_nonneg (by positivity) (integral_nonneg fun _ => normSq6_nonneg _)))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hbound_int
      exact hbound_int
  calc (Real.pi / κ_max) * (∫ lam : ℝ, χ lam ^ 2) * Q_int
      = ∫ lam : ℝ, χ lam ^ 2 * ((Real.pi / κ_max) * Q_int) := by
        rw [integral_mul_const]; ring
    _ ≤ frozenNormalForm F a₁ a₂ b χ (fun i => u i) := by
        unfold frozenNormalForm
        exact integral_mono (hχ_int.mul_const _) hRHS_int fun lam =>
          mul_le_mul_of_nonneg_left (hlam_lower lam) (sq_nonneg _)

/-- **Exact Plancherel factorization identity for `frozenNormalForm`**:
for any continuous slope cutoff `χ` supported in `[-S, S]` and any strictly convex bend
`κ_min ≤ κ(θ) ≤ κ_max`,
`frozenNormalForm F a₁ a₂ b χ u = ∫ ν, scatNormalQuadWeighted ... (scatChiWeight F S χ) (𝓕 u ν)`,
giving both the exact lower and exact upper symbol identities with zero remainder. -/
theorem frozenNormalForm_eq_scatWeighted {F κ_min κ_max a₁ a₂ b S : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_supp : ∀ lam : ℝ, S < |lam| → χ lam = 0)
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    frozenNormalForm F a₁ a₂ b χ (fun i => u i) =
      ∫ ν : E3, scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
        (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
  have hSle : -S ≤ S := by linarith
  have hplanch : ∀ (lam θ : ℝ),
      ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2 =
        ∫ ν : E3,
          (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖)) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 := by
    intro lam θ
    have hκθ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) :=
      lt_of_lt_of_le hκmin (hbend θ).1
    rw [← integral_norm_sq_fourier_eq (integrable_frozenTensorXRay (lam := lam) hF hκθ u)
      (memLp_two_frozenTensorXRay (lam := lam) hF hκθ u)]
    refine integral_congr_ae (.of_forall fun ν => ?_)
    dsimp only
    rw [fourier_frozenTensorXRay (lam := lam) hF hκθ u ν, norm_mul, mul_pow,
      norm_sq_parabolicGaussFactor hF hκθ]
    have hq : 2 * Real.pi * (ν 1 * Real.cos θ + ν 2 * Real.sin θ) =
        2 * Real.pi * ν 1 * Real.cos θ + 2 * Real.pi * ν 2 * Real.sin θ := by ring
    rw [hq]
  set M_sym : ℝ := (6 / F) * ((2 * κ_max / F + 2 * κ_max / F) ^ 2 + 8 +
    16 * κ_max / F + 4 * (κ_max / F) ^ 2 + 1)
  set C_sym : ℝ := (Real.pi / κ_min) * Real.exp (F * S ^ 2 / (2 * κ_min)) * M_sym
  set Φ : ℝ → ℝ → E3 → ℝ := fun lam θ ν =>
    χ lam ^ 2 *
      ((Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
          ‖zParam F (2 * Real.pi * ν 0)‖)) *
        Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
            2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
            ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
        Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
        ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
          (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2)
  have hΦ_cont : Continuous (fun q : (ℝ × ℝ) × E3 => Φ q.1.1 q.1.2 q.2) :=
    ((hχ_cont.comp (continuous_fst.comp continuous_fst)).pow 2).mul
      (continuous_planchIntegrand_comp hF hκmin (fun t => (hbend t).1)
        (continuous_fst.comp continuous_fst) continuous_snd (continuous_snd.comp continuous_fst) u)
  have hΦ_bd : ∀ lam ∈ Set.Ioc (-S) S, ∀ (θ : ℝ) (ν : E3),
      Φ lam θ ν ≤ χ lam ^ 2 * C_sym * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
    intro lam hlam θ ν
    have hlam2 : lam ^ 2 ≤ S ^ 2 := by nlinarith [hlam.1, hlam.2]
    have hκθ := (hbend θ).1
    have hr := rayEval_norm_sq_le hF hκmin a₁ a₂ b
      (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ (hbend θ)
      (fun i => 𝓕 (u i : E3 → ℂ) ν)
    have hpi_le : Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ Real.pi / κ_min :=
      div_le_div_of_nonneg_left Real.pi_pos.le hκmin hκθ
    have hexp_le :
        Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) ≤
          Real.exp (F * S ^ 2 / (2 * κ_min)) :=
      Real.exp_le_exp.2 (div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith))
    dsimp only [Φ, C_sym]
    have hrew :
        (Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
            ‖zParam F (2 * Real.pi * ν 0)‖)) *
          Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
              2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
          Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
          ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
            (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2 =
        ((Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
          Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)))) *
          ((1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun i => 𝓕 (u i : E3 → ℂ) ν)‖ ^ 2) := by ring
    rw [hrew]
    have hmain := mul_le_mul (mul_le_mul hpi_le hexp_le (Real.exp_pos _).le (by positivity))
      hr (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hmain (sq_nonneg (χ lam))
    linarith
  have hΦ_int : Integrable (fun q : (ℝ × ℝ) × E3 => Φ q.1.1 q.1.2 q.2)
      (((volume.restrict (Set.Ioc (-S) S)).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))).prod volume) := by
    have h1 : IntegrableOn (fun lam : ℝ => χ lam ^ 2 * C_sym) (Set.Ioc (-S) S) volume :=
      (((hχ_cont.pow 2).mul continuous_const).intervalIntegrable (-S) S).1
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hdom : Integrable (fun q : (ℝ × ℝ) × E3 =>
        (χ q.1.1 ^ 2 * C_sym) * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) q.2))
        (((volume.restrict (Set.Ioc (-S) S)).prod
          (volume.restrict (Set.Ioc 0 (2 * Real.pi)))).prod volume) := by
      simpa only [mul_one] using (h1.mul_prod h2).mul_prod (integrable_normSq6_fourier u)
    refine hdom.mono' hΦ_cont.aestronglyMeasurable ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Ioc (-S) S)).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi))), p.1 ∈ Set.Ioc (-S) S :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hae : ∀ᵐ q : (ℝ × ℝ) × E3 ∂(((volume.restrict (Set.Ioc (-S) S)).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))).prod volume), q.1.1 ∈ Set.Ioc (-S) S :=
      Measure.quasiMeasurePreserving_fst.ae hae1
    filter_upwards [hae] with ⟨⟨lam, θ⟩, ν⟩ hlam
    have hκθ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) :=
      lt_of_lt_of_le hκmin (hbend θ).1
    rw [Real.norm_of_nonneg (by dsimp only [Φ]; positivity)]
    exact hΦ_bd lam hlam θ ν
  have hfn_eq_Ioc : frozenNormalForm F a₁ a₂ b χ (fun i => u i) =
      ∫ lam in Set.Ioc (-S) S, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ ν : E3, Φ lam θ ν := by
    unfold frozenNormalForm
    have hsupp_eq : (fun lam : ℝ => χ lam ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) =
        Set.indicator (Set.Ioc (-S) S) (fun lam : ℝ => χ lam ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2) := by
      ext lam
      by_cases hmem : lam ∈ Set.Ioc (-S) S
      · simp [Set.indicator_of_mem hmem]
      · simp only [Set.indicator_of_notMem hmem]
        have hχ0 : χ lam = 0 := by
          by_cases hlt : lam = -S
          · subst hlt
            have hlim : Tendsto (fun t : ℝ => χ (-S - t)) (𝓝[>] 0) (𝓝 (χ (-S))) := by
              have hc : ContinuousAt (fun t : ℝ => χ (-S - t)) 0 :=
                (hχ_cont.comp (continuous_const.sub continuous_id)).continuousAt
              simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
            have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), χ (-S - t) = 0 := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              rw [Set.mem_Ioi] at ht
              exact hχ_supp (-S - t) (by rw [abs_of_neg (by linarith)]; linarith)
            exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
          · apply hχ_supp
            rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
            rcases hmem with h1 | h2
            · have hlt' : lam < -S := lt_of_le_of_ne h1 hlt
              rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
        simp [hχ0]
    rw [hsupp_eq, integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun lam _ => ?_
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [hplanch lam θ, ← integral_const_mul]
  rw [hfn_eq_Ioc]
  have hswap1 := integral_prod_symm (fun q : (ℝ × ℝ) × E3 => Φ q.1.1 q.1.2 q.2) hΦ_int
  have hfold_lhs :
      ∫ lam in Set.Ioc (-S) S, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫ ν : E3, Φ lam θ ν =
        ∫ q : (ℝ × ℝ) × E3, Φ q.1.1 q.1.2 q.2
          ∂(((volume.restrict (Set.Ioc (-S) S)).prod
            (volume.restrict (Set.Ioc 0 (2 * Real.pi)))).prod volume) := by
    rw [integral_prod _ hΦ_int, integral_prod _ hΦ_int.integral_prod_left]
  rw [hfold_lhs, hswap1]
  refine integral_congr_ae (.of_forall fun ν => ?_)
  have hslice_int : Integrable (fun p : ℝ × ℝ => Φ p.1 p.2 ν)
      ((volume.restrict (Set.Ioc (-S) S)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    have h1 : IntegrableOn
        (fun lam : ℝ => χ lam ^ 2 * C_sym * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν))
        (Set.Ioc (-S) S) volume :=
      ((((hχ_cont.pow 2).mul continuous_const).mul continuous_const).intervalIntegrable (-S) S).1
    have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 (2 * Real.pi)) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        χ p.1 ^ 2 * C_sym * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν))
        ((volume.restrict (Set.Ioc (-S) S)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      simpa only [mul_one] using h1.mul_prod h2
    refine hdom.mono' (hΦ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with ⟨lam, θ⟩ hlam
    have hκθ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) :=
      lt_of_lt_of_le hκmin (hbend θ).1
    rw [Real.norm_of_nonneg (by dsimp only [Φ]; positivity)]
    exact hΦ_bd lam hlam θ ν
  dsimp only
  rw [integral_prod_symm (fun p : ℝ × ℝ => Φ p.1 p.2 ν) hslice_int]
  unfold scatNormalQuadWeighted scatChiWeight
  rw [intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  rw [intervalIntegral.integral_of_le hSle, ← integral_const_mul, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun lam _ => ?_
  dsimp only [Φ]
  ring

/-- Standalone upper bound `gaugePenalty ≤ C_d * normSq6 U` for integrability of `gaugePenalty`. -/
private lemma gaugePenalty_le_const_mul {F : ℝ} (hF : 0 < F) (a₁ a₂ b ξ e₁ e₂ : ℝ)
    (U : Fin 6 → ℂ) :
    gaugePenalty F a₁ a₂ b ξ e₁ e₂ U ≤
      (6 / F) * (1 + 2 * (|a₁| + |a₂| + 2 * |b|) / F) ^ 2 * 3 * normSq6 U := by
  set R := Real.sqrt (‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  have hRp : F ≤ R := by
    have hz := le_norm_zParam hF ξ
    calc F = Real.sqrt (F ^ 2) := (Real.sqrt_sq hF.le).symm
      _ ≤ R := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg e₁, sq_nonneg e₂])
  have hRpos : 0 < R := lt_of_lt_of_le hF hRp
  have hRsq : R ^ 2 = ‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hzR : ‖zParam F ξ‖ ≤ R := by
    have hsq : ‖zParam F ξ‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg e₁, sq_nonneg e₂]
    nlinarith [norm_nonneg (zParam F ξ)]
  have he1R : |e₁| ≤ R := by
    have hsq : |e₁| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs]; linarith [sq_nonneg ‖zParam F ξ‖, sq_nonneg e₂]
    nlinarith [abs_nonneg e₁]
  have he2R : |e₂| ≤ R := by
    have hsq : |e₂| ^ 2 ≤ R ^ 2 := by
      rw [sq_abs]; linarith [sq_nonneg ‖zParam F ξ‖, sq_nonneg e₁]
    nlinarith [abs_nonneg e₂]
  set B : ℝ := 1 + 2 * (|a₁| + |a₂| + 2 * |b|) / F
  have hB0 : 1 ≤ B := by
    have : 0 ≤ 2 * (|a₁| + |a₂| + 2 * |b|) / F := by positivity
    dsimp only [B]; linarith
  have hsq2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    rwa [Real.sqrt_one] at h
  have hsq2_le : Real.sqrt 2 ≤ 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h2a1 : 2 * |a₁| ≤ B * R := by
    have hle : 2 * |a₁| / F ≤ B := by
      have : 0 ≤ 2 * (|a₂| + 2 * |b|) / F := by positivity
      dsimp only [B]
      have hsp : 2 * (|a₁| + |a₂| + 2 * |b|) / F = 2 * |a₁| / F + 2 * (|a₂| + 2 * |b|) / F := by
        ring
      linarith
    calc 2 * |a₁| = (2 * |a₁| / F) * F := by field_simp [hF.ne']
      _ ≤ B * R := mul_le_mul hle hRp hF.le (by linarith)
  have h2a2 : 2 * |a₂| ≤ B * R := by
    have hle : 2 * |a₂| / F ≤ B := by
      have : 0 ≤ 2 * (|a₁| + 2 * |b|) / F := by positivity
      dsimp only [B]
      have hsp : 2 * (|a₁| + |a₂| + 2 * |b|) / F = 2 * |a₂| / F + 2 * (|a₁| + 2 * |b|) / F := by
        ring
      linarith
    calc 2 * |a₂| = (2 * |a₂| / F) * F := by field_simp [hF.ne']
      _ ≤ B * R := mul_le_mul hle hRp hF.le (by linarith)
  have h2b : 2 * Real.sqrt 2 * |b| ≤ B * R := by
    have hle : 4 * |b| / F ≤ B := by
      have : 0 ≤ 2 * (|a₁| + |a₂|) / F := by positivity
      dsimp only [B]
      have hsp : 2 * (|a₁| + |a₂| + 2 * |b|) / F = 4 * |b| / F + 2 * (|a₁| + |a₂|) / F := by ring
      linarith
    calc 2 * Real.sqrt 2 * |b| ≤ 4 * |b| := by nlinarith [abs_nonneg b]
      _ = (4 * |b| / F) * F := by field_simp [hF.ne']
      _ ≤ B * R := mul_le_mul hle hRp hF.le (by linarith)
  have hzb_n : ‖starRingEnd ℂ (zParam F ξ)‖ ≤ B * R := by rw [Complex.norm_conj]; nlinarith
  have hzb_d : ‖starRingEnd ℂ (zParam F ξ)‖ / Real.sqrt 2 ≤ B * R :=
    (div_le_self (norm_nonneg _) hsq2_ge).trans hzb_n
  have he1_n : |e₁| ≤ B * R := by nlinarith
  have he1_d : |e₁| / Real.sqrt 2 ≤ B * R := (div_le_self (abs_nonneg _) hsq2_ge).trans he1_n
  have he2_n : |e₂| ≤ B * R := by nlinarith
  have he2_d : |e₂| / Real.sqrt 2 ≤ B * R := (div_le_self (abs_nonneg _) hsq2_ge).trans he2_n
  have hBR_nn : 0 ≤ B * R := by positivity
  have hrow : ∀ j : Fin 3,
      ‖divScatCurved F a₁ a₂ b ξ e₁ e₂ U j‖ ^ 2 ≤ 6 * (B * R) ^ 2 * normSq6 U := by
    intro j
    have h1 : ‖divScatCurved F a₁ a₂ b ξ e₁ e₂ U j‖ ≤ (B * R) * ∑ i : Fin 6, ‖U i‖ := by
      have hu0 := norm_nonneg (U 0); have hu1 := norm_nonneg (U 1); have hu2 := norm_nonneg (U 2)
      have hu3 := norm_nonneg (U 3); have hu4 := norm_nonneg (U 4); have hu5 := norm_nonneg (U 5)
      fin_cases j
      · simp only [divScatCurved, Fin.sum_univ_six, mul_add]
        have ht1 := norm_add_le
          (-starRingEnd ℂ (zParam F ξ) * U 0 + 2 * (a₁ : ℂ) * U 1 + 2 * (a₂ : ℂ) * U 2 -
            Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 3 -
            Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 4)
          (2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * U 5)
        have ht2 := norm_sub_le
          (-starRingEnd ℂ (zParam F ξ) * U 0 + 2 * (a₁ : ℂ) * U 1 + 2 * (a₂ : ℂ) * U 2 -
            Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 3)
          (Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 4)
        have ht3 := norm_sub_le
          (-starRingEnd ℂ (zParam F ξ) * U 0 + 2 * (a₁ : ℂ) * U 1 + 2 * (a₂ : ℂ) * U 2)
          (Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 3)
        have ht4 := norm_add_le
          (-starRingEnd ℂ (zParam F ξ) * U 0 + 2 * (a₁ : ℂ) * U 1) (2 * (a₂ : ℂ) * U 2)
        have ht5 := norm_add_le (-starRingEnd ℂ (zParam F ξ) * U 0) (2 * (a₁ : ℂ) * U 1)
        have hm0 : ‖-starRingEnd ℂ (zParam F ξ) * U 0‖ ≤ B * R * ‖U 0‖ := by
          rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_right hzb_n hu0
        have hm1 : ‖2 * (a₁ : ℂ) * U 1‖ ≤ B * R * ‖U 1‖ := by
          rw [norm_mul, norm_mul, hnorm2, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h2a1 hu1
        have hm2 : ‖2 * (a₂ : ℂ) * U 2‖ ≤ B * R * ‖U 2‖ := by
          rw [norm_mul, norm_mul, hnorm2, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h2a2 hu2
        have hm3 : ‖Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 3‖ ≤ B * R * ‖U 3‖ := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          exact mul_le_mul_of_nonneg_right he1_d hu3
        have hm4 : ‖Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 4‖ ≤ B * R * ‖U 4‖ := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          exact mul_le_mul_of_nonneg_right he2_d hu4
        have hm5 : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ) * U 5‖ ≤ B * R * ‖U 5‖ := by
          rw [norm_mul, norm_mul, norm_mul, hnorm2, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h2b hu5
        linarith only [ht1, ht2, ht3, ht4, ht5, hm0, hm1, hm2, hm3, hm4, hm5]
      · simp only [divScatCurved, Fin.sum_univ_six, mul_add]
        have ht1 := norm_sub_le
          (-Complex.I * (e₁ : ℂ) * U 1 -
            starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 3)
          (Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 5)
        have ht2 := norm_sub_le (-Complex.I * (e₁ : ℂ) * U 1)
          (starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 3)
        have hm1 : ‖-Complex.I * (e₁ : ℂ) * U 1‖ ≤ B * R * ‖U 1‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right he1_n hu1
        have hm3 : ‖starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 3‖ ≤
            B * R * ‖U 3‖ := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          exact mul_le_mul_of_nonneg_right hzb_d hu3
        have hm5 : ‖Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 5‖ ≤ B * R * ‖U 5‖ := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          exact mul_le_mul_of_nonneg_right he2_d hu5
        have h0 : 0 ≤ B * R * ‖U 0‖ := mul_nonneg hBR_nn hu0
        have h2 : 0 ≤ B * R * ‖U 2‖ := mul_nonneg hBR_nn hu2
        have h4 : 0 ≤ B * R * ‖U 4‖ := mul_nonneg hBR_nn hu4
        linarith only [ht1, ht2, hm1, hm3, hm5, h0, h2, h4]
      · simp only [divScatCurved, Fin.sum_univ_six, mul_add]
        have ht1 := norm_sub_le
          (-Complex.I * (e₂ : ℂ) * U 2 -
            starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 4)
          (Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 5)
        have ht2 := norm_sub_le (-Complex.I * (e₂ : ℂ) * U 2)
          (starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 4)
        have hm2 : ‖-Complex.I * (e₂ : ℂ) * U 2‖ ≤ B * R * ‖U 2‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right he2_n hu2
        have hm4 : ‖starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 4‖ ≤
            B * R * ‖U 4‖ := by
          rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          exact mul_le_mul_of_nonneg_right hzb_d hu4
        have hm5 : ‖Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) * U 5‖ ≤ B * R * ‖U 5‖ := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          exact mul_le_mul_of_nonneg_right he1_d hu5
        have h0 : 0 ≤ B * R * ‖U 0‖ := mul_nonneg hBR_nn hu0
        have h1 : 0 ≤ B * R * ‖U 1‖ := mul_nonneg hBR_nn hu1
        have h3 : 0 ≤ B * R * ‖U 3‖ := mul_nonneg hBR_nn hu3
        linarith only [ht1, ht2, hm2, hm4, hm5, h0, h1, h3]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hfin : (∑ i : Fin 6, ‖U i‖) ^ 2 ≤ 6 * normSq6 U := by
      simpa [normSq6, Fin.sum_univ_six] using sq_sum6_le (fun i : Fin 6 => ‖U i‖)
    calc _ ≤ (B * R) ^ 2 * (∑ i : Fin 6, ‖U i‖) ^ 2 := by rwa [mul_pow] at hsq
      _ ≤ (B * R) ^ 2 * (6 * normSq6 U) := mul_le_mul_of_nonneg_left hfin (sq_nonneg _)
      _ = 6 * (B * R) ^ 2 * normSq6 U := by ring
  unfold gaugePenalty
  have h3 : normSq3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ U) ≤ 3 * (6 * (B * R) ^ 2 * normSq6 U) := by
    unfold normSq3
    linarith only [hrow 0, hrow 1, hrow 2]
  calc (1 / R ^ 3) * normSq3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ U)
      ≤ (1 / R ^ 3) * (3 * (6 * (B * R) ^ 2 * normSq6 U)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (6 / R) * B ^ 2 * 3 * normSq6 U := by field_simp [hRpos.ne']
    _ ≤ (6 / F) * B ^ 2 * 3 * normSq6 U := by
        have h1 : 6 / R ≤ 6 / F := div_le_div_of_nonneg_left (by norm_num) hF hRp
        have hnn := normSq6_nonneg U
        gcongr

/-- **Headline Theorem (`BR-T3-SCAT-2` Physical-Space `H^{-1/2}_F` Coercivity)**:
for every exponential weight `F > 0`, strict convexity bounds `0 < κ_min ≤ κ_max`, and nontrivial
compactly supported continuous slope cutoff `χ` on `[-S, S]` (`0 < ∫ χ²`), there exists an
explicitly uniform constant `c > 0` such that for EVERY anisotropic bend `(a₁, a₂, b)` with
`κ_min ≤ bendForm a₁ a₂ b (cos θ) (sin θ) ≤ κ_max` and EVERY Schwartz symmetric 2-tensor field
`u : Fin 6 → 𝓢(E3, ℂ)`:
`c * halfSobolevNormSq6 F u ≤ frozenNormalForm F a₁ a₂ b χ u + negThreeHalfSobolevNormSq3 F (div)`.
-/
theorem frozen_tensor_xray_half_sobolev_coercive {F κ_min κ_max S : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_supp : ∀ lam : ℝ, S < |lam| → χ lam = 0)
    (hχ_pos : 0 < ∫ lam : ℝ, χ lam ^ 2) :
    ∃ c > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → 𝓢(E3, ℂ),
        c * halfSobolevNormSq6 F (fun i => u i) ≤
          frozenNormalForm F a₁ a₂ b χ (fun i => u i) +
            negThreeHalfSobolevNormSq3 F (divScatCurvedOp F a₁ a₂ b (fun i => u i)) := by
  obtain ⟨c₀, hc₀, hsym⟩ := scattering_tensor_symbol_order_minus_one_coercive hF hκmin hκle
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set α : ℝ := (Real.pi / κ_max) * ∫ lam : ℝ, χ lam ^ 2
  have hα : 0 < α := mul_pos (div_pos Real.pi_pos hκmax) hχ_pos
  set m : ℝ := min α 1
  have hm : 0 < m := lt_min hα one_pos
  refine ⟨m * c₀, mul_pos hm hc₀, fun a₁ a₂ b hbend u => ?_⟩
  have hgauge_eq :
      negThreeHalfSobolevNormSq3 F (divScatCurvedOp F a₁ a₂ b (fun i => u i)) =
        ∫ ν : E3, gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
    unfold negThreeHalfSobolevNormSq3 gaugePenalty
    refine integral_congr_ae (.of_forall fun ν => ?_)
    dsimp only
    have hnorm : ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2 = F ^ 2 + (2 * Real.pi * ν 0) ^ 2 :=
      norm_sq_zParam F _
    have hdiv : (fun j => 𝓕 (divScatCurvedOp F a₁ a₂ b (fun i => u i) j) ν) =
        divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (fun i => 𝓕 (u i : E3 → ℂ) ν) :=
      funext fun j => fourier_divScatCurvedOp F a₁ a₂ b u j ν
    rw [hnorm, hdiv]
  have hgauge_int : Integrable (fun ν : E3 =>
      gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    have hF_cont : ∀ i : Fin 6, Continuous (fun ν : E3 => 𝓕 (u i : E3 → ℂ) ν) := fun i =>
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (u i).integrable
    have hν0 : Continuous (fun ν : E3 => 2 * Real.pi * ν 0) :=
      continuous_const.mul (PiLp.continuous_apply 2 _ 0)
    have hν1 : Continuous (fun ν : E3 => 2 * Real.pi * ν 1) :=
      continuous_const.mul (PiLp.continuous_apply 2 _ 1)
    have hν2 : Continuous (fun ν : E3 => 2 * Real.pi * ν 2) :=
      continuous_const.mul (PiLp.continuous_apply 2 _ 2)
    have hz_c := continuous_zParam_comp F hν0
    have hzb_c : Continuous (fun ν : E3 => starRingEnd ℂ (zParam F (2 * Real.pi * ν 0))) :=
      Complex.continuous_conj.comp hz_c
    have hcont : Continuous (fun ν : E3 =>
        gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
      have hd0 : Continuous (fun ν : E3 =>
          divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun i => 𝓕 (u i : E3 → ℂ) ν) 0) := by
        simp only [divScatCurved]
        have h0 := hF_cont 0; have h1 := hF_cont 1; have h2 := hF_cont 2
        have h3 := hF_cont 3; have h4 := hF_cont 4; have h5 := hF_cont 5
        fun_prop
      have hd1 : Continuous (fun ν : E3 =>
          divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun i => 𝓕 (u i : E3 → ℂ) ν) 1) := by
        simp only [divScatCurved]
        have h1 := hF_cont 1; have h3 := hF_cont 3; have h5 := hF_cont 5
        fun_prop
      have hd2 : Continuous (fun ν : E3 =>
          divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun i => 𝓕 (u i : E3 → ℂ) ν) 2) := by
        simp only [divScatCurved]
        have h2 := hF_cont 2; have h4 := hF_cont 4; have h5 := hF_cont 5
        fun_prop
      have hden_c : Continuous (fun ν : E3 =>
          Real.sqrt (‖zParam F (2 * Real.pi * ν 0)‖ ^ 2 +
            (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 3) := by fun_prop
      have hden_ne : ∀ ν : E3,
          Real.sqrt (‖zParam F (2 * Real.pi * ν 0)‖ ^ 2 +
            (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 3 ≠ 0 := fun ν => by
        have := norm_zParam_pos hF (2 * Real.pi * ν 0)
        positivity
      unfold gaugePenalty normSq3
      exact (continuous_const.div hden_c hden_ne).mul
        (((hd0.norm.pow 2).add (hd1.norm.pow 2)).add (hd2.norm.pow 2))
    set C_d : ℝ := (6 / F) * (1 + 2 * (|a₁| + |a₂| + 2 * |b|) / F) ^ 2 * 3
    refine ((integrable_normSq6_fourier u).const_mul C_d).mono' hcont.aestronglyMeasurable
      (.of_forall fun ν => ?_)
    have hgnn : 0 ≤ gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
        (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
      unfold gaugePenalty; exact mul_nonneg (by positivity) (normSq3_nonneg _)
    rw [Real.norm_of_nonneg hgnn]
    exact gaugePenalty_le_const_mul hF a₁ a₂ b _ _ _ _
  have hscat_int : Integrable (fun ν : E3 =>
      scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    have h := (integrable_prod_scatNormal hF hκmin hbend u).integral_prod_left
    refine h.congr (.of_forall fun ν => ?_)
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp only [scatNormalQuad, intervalIntegral.integral_of_le h2pi_nn]
  have hQ_nn : 0 ≤ ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
      (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) :=
    integral_nonneg fun ν => intervalIntegral.integral_nonneg (by positivity) fun _ _ =>
      by positivity
  have hG_nn : 0 ≤ ∫ ν : E3, gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
      (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) :=
    integral_nonneg fun ν => by
      unfold gaugePenalty; exact mul_nonneg (by positivity) (normSq3_nonneg _)
  have hint_sym :
      c₀ * halfSobolevNormSq6 F (fun i => u i) ≤
        (∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)) +
        (∫ ν : E3, gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    unfold halfSobolevNormSq6
    rw [← integral_const_mul, ← integral_add hscat_int hgauge_int]
    refine integral_mono ((integrable_halfSobolev6 hF u).const_mul c₀)
      (hscat_int.add hgauge_int) fun ν => ?_
    have hpt := hsym a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend
      (fun i => 𝓕 (u i : E3 → ℂ) ν)
    calc c₀ * ((1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
            (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)) *
            normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν))
        = c₀ / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
            (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
            normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) := by ring
      _ ≤ _ := hpt
  have hnorm_low := frozenNormalForm_ge_scatNormalQuad hF hκmin hS hbend hχ_cont hχ_supp u
  rw [hgauge_eq]
  calc (m * c₀) * halfSobolevNormSq6 F (fun i => u i)
      = m * (c₀ * halfSobolevNormSq6 F (fun i => u i)) := by ring
    _ ≤ m * ((∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)) +
        (∫ ν : E3, gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν))) :=
        mul_le_mul_of_nonneg_left hint_sym hm.le
    _ = m * (∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)) +
        m * (∫ ν : E3, gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by ring
    _ ≤ α * (∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)) +
        1 * (∫ ν : E3, gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν)) :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left α 1) hQ_nn)
          (mul_le_mul_of_nonneg_right (min_le_right α 1) hG_nn)
    _ ≤ frozenNormalForm F a₁ a₂ b χ (fun i => u i) +
        ∫ ν : E3, gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
        rw [one_mul]
        exact add_le_add hnorm_low le_rfl

private lemma tent_cutoff_props {ε : ℝ} (hε : 0 < ε) :
    let χ : ℝ → ℝ := fun lam => max (ε - |lam|) 0
    Continuous χ ∧ (∀ lam : ℝ, ε < |lam| → χ lam = 0) ∧ 0 < ∫ lam : ℝ, χ lam ^ 2 := by
  let χ : ℝ → ℝ := fun lam => max (ε - |lam|) 0
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_supp : ∀ lam : ℝ, ε < |lam| → χ lam = 0 := fun lam h => by
    simp [χ, max_eq_right (by linarith : ε - |lam| ≤ 0)]
  have hχ_pos : 0 < ∫ lam : ℝ, χ lam ^ 2 := by
    have hcs : HasCompactSupport (fun lam : ℝ => χ lam ^ 2) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := -ε) (b := ε)) fun lam hlam => ?_
      have hgt : ε < |lam| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hlam
        rcases hlam with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [hχ_supp lam hgt]
    have hint : Integrable (fun lam : ℝ => χ lam ^ 2) :=
      (hχ_cont.pow 2).integrable_of_hasCompactSupport hcs
    have hne : χ 0 ^ 2 ≠ 0 := by
      simp only [χ, abs_zero, sub_zero, max_eq_left hε.le]
      positivity
    exact integral_pos_of_integrable_nonneg_ne_zero (hχ_cont.pow 2) hint
      (fun _ => sq_nonneg _) hne
  exact ⟨hχ_cont, hχ_supp, hχ_pos⟩

private lemma frozenNormalForm_eq_zero_of_aperture {F a₁ a₂ b ε : ℝ}
    {χ : ℝ → ℝ} (hχ_supp : ∀ lam : ℝ, ε < |lam| → χ lam = 0)
    (u : Fin 6 → 𝓢(E3, ℂ))
    (hxray : ∀ lam : ℝ, |lam| ≤ ε → ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ x : E3,
      frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x = 0) :
    frozenNormalForm F a₁ a₂ b χ (fun i => u i) = 0 := by
  unfold frozenNormalForm
  refine integral_eq_zero_of_ae (.of_forall fun lam => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hlam : |lam| ≤ ε
  · have hθ0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ x : E3, ‖frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => ?_
      have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hθ.1.le, hθ.2⟩
      simp [hxray lam hlam θ hθ']
    rw [hθ0, mul_zero]
  · push Not at hlam
    simp [hχ_supp lam hlam]

/-- **Corollary 1 (`BR-T3-SCAT-2` Physical-Space Solenoidal Injectivity)**:
if a curved-solenoidal Schwartz symmetric 2-tensor field `u : Fin 6 → 𝓢(E3, ℂ)` has vanishing
frozen parabolic X-ray transform on ANY arbitrarily small slope aperture `|λ| ≤ ε` (`ε > 0`),
then `u = 0` identically. -/
theorem frozen_tensor_xray_solenoidal_injective {F κ_min κ_max a₁ a₂ b ε : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (u : Fin 6 → 𝓢(E3, ℂ))
    (hsol : ∀ (j : Fin 3) (x : E3), divScatCurvedOp F a₁ a₂ b (fun i => u i) j x = 0)
    (hxray : ∀ lam : ℝ, |lam| ≤ ε → ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ x : E3,
      frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x = 0) :
    ∀ (i : Fin 6) (x : E3), u i x = 0 := by
  let χ : ℝ → ℝ := fun lam => max (ε - |lam|) 0
  obtain ⟨hχ_cont, hχ_supp, hχ_pos⟩ := tent_cutoff_props hε
  obtain ⟨c, hc, hcoerc⟩ :=
    frozen_tensor_xray_half_sobolev_coercive hF hκmin hκle hε hχ_cont hχ_supp hχ_pos
  have hbound := hcoerc a₁ a₂ b hbend u
  have hNF0 := frozenNormalForm_eq_zero_of_aperture (F := F) (a₁ := a₁) (a₂ := a₂) (b := b)
    hχ_supp u hxray
  have hDiv0 : negThreeHalfSobolevNormSq3 F (divScatCurvedOp F a₁ a₂ b (fun i => u i)) = 0 := by
    unfold negThreeHalfSobolevNormSq3
    refine integral_eq_zero_of_ae (.of_forall fun ν => ?_)
    have h0 : ∀ j : Fin 3, 𝓕 (divScatCurvedOp F a₁ a₂ b (fun i => u i) j) ν = 0 := fun j => by
      have hfn : divScatCurvedOp F a₁ a₂ b (fun i => u i) j = 0 := funext fun x => hsol j x
      rw [hfn]
      change ∫ x : E3, Real.fourierChar (-inner ℝ x ν) • (0 : ℂ) = 0
      simp
    simp [normSq3, h0]
  rw [hNF0, hDiv0, add_zero] at hbound
  have hH_le : halfSobolevNormSq6 F (fun i => u i) ≤ 0 := by nlinarith
  have hH_ge : 0 ≤ halfSobolevNormSq6 F (fun i => u i) :=
    integral_nonneg fun ν => mul_nonneg (by positivity) (normSq6_nonneg _)
  have hH_eq : halfSobolevNormSq6 F (fun i => u i) = 0 := le_antisymm hH_le hH_ge
  have hae : (fun ν : E3 =>
      (1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
          (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)) *
        normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ν => mul_nonneg (by positivity) (normSq6_nonneg _))
      (integrable_halfSobolev6 hF u)).1 hH_eq
  have hall : ∀ ν : E3,
      (1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
          (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)) *
        normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) = 0 :=
    fun ν => congrFun (MeasureTheory.Measure.eq_of_ae_eq hae
      (continuous_halfSobolev6_integrand hF u) continuous_const) ν
  have hF0 : ∀ (i : Fin 6) (ν : E3), 𝓕 (u i : E3 → ℂ) ν = 0 := by
    intro i ν
    have hν := hall ν
    have hpos : 0 < 1 / Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
        (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) := by positivity
    have h60 : normSq6 (fun j => 𝓕 (u j : E3 → ℂ) ν) = 0 :=
      (mul_eq_zero.1 hν).resolve_left hpos.ne'
    have hle : ‖𝓕 (u i : E3 → ℂ) ν‖ ^ 2 ≤ normSq6 (fun j => 𝓕 (u j : E3 → ℂ) ν) := by
      unfold normSq6
      have h0 := sq_nonneg ‖𝓕 (u 0 : E3 → ℂ) ν‖
      have h1 := sq_nonneg ‖𝓕 (u 1 : E3 → ℂ) ν‖
      have h2 := sq_nonneg ‖𝓕 (u 2 : E3 → ℂ) ν‖
      have h3 := sq_nonneg ‖𝓕 (u 3 : E3 → ℂ) ν‖
      have h4 := sq_nonneg ‖𝓕 (u 4 : E3 → ℂ) ν‖
      have h5 := sq_nonneg ‖𝓕 (u 5 : E3 → ℂ) ν‖
      match i with
      | 0 => linarith
      | 1 => linarith
      | 2 => linarith
      | 3 => linarith
      | 4 => linarith
      | 5 => linarith
    have hsq0 : ‖𝓕 (u i : E3 → ℂ) ν‖ ^ 2 = 0 := le_antisymm (h60 ▸ hle) (sq_nonneg _)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  intro i x
  have hFz : 𝓕 (u i : E3 → ℂ) = 0 := funext (hF0 i)
  have hinv := congrFun ((u i).continuous.fourierInv_fourier_eq (u i).integrable
    (by rw [hFz]; exact integrable_zero _ _ _)) x
  rw [← hinv, hFz]
  rw [Real.fourierInv_eq]
  simp

/-- **Corollary 2 (`BR-T3-SCAT-2` Normal-Gauge Injectivity, Zero Solenoidal Penalty)**:
if a purely tangential Schwartz symmetric 2-tensor field `u : Fin 6 → 𝓢(E3, ℂ)` in normal gauge
(`u₀ = u₃ = u₄ = 0`) has vanishing frozen parabolic X-ray transform on ANY arbitrarily small slope
aperture `|λ| ≤ ε`, then `u = 0` identically (without imposing `div_F^{curv} u = 0`!). -/
theorem frozen_normalGauge_injective {F κ_min κ_max a₁ a₂ b ε : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hε : 0 < ε)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (u : Fin 6 → 𝓢(E3, ℂ))
    (hng0 : ∀ x : E3, u 0 x = 0) (hng3 : ∀ x : E3, u 3 x = 0) (hng4 : ∀ x : E3, u 4 x = 0)
    (hxray : ∀ lam : ℝ, |lam| ≤ ε → ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ x : E3,
      frozenTensorXRay F a₁ a₂ b lam θ (fun i => u i) x = 0) :
    ∀ (i : Fin 6) (x : E3), u i x = 0 := by
  let χ : ℝ → ℝ := fun lam => max (ε - |lam|) 0
  obtain ⟨hχ_cont, hχ_supp, hχ_pos⟩ := tent_cutoff_props hε
  have hNF0 := frozenNormalForm_eq_zero_of_aperture (F := F) (a₁ := a₁) (a₂ := a₂) (b := b)
    hχ_supp u hxray
  have hlow := frozenNormalForm_ge_scatNormalQuad hF hκmin hε hbend hχ_cont hχ_supp u
  rw [hNF0] at hlow
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hα : 0 < (Real.pi / κ_max) * ∫ lam : ℝ, χ lam ^ 2 :=
    mul_pos (div_pos Real.pi_pos hκmax) hχ_pos
  have hQ_le : ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
      (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) ≤ 0 := by nlinarith
  have hQ_ge : 0 ≤ ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
      (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) :=
    integral_nonneg fun ν => intervalIntegral.integral_nonneg (by positivity) fun _ _ =>
      by positivity
  have hQ_eq : ∫ ν : E3, scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
      (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν) = 0 := le_antisymm hQ_le hQ_ge
  have hQ_cont : Continuous (fun ν : E3 =>
      scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    unfold scatNormalQuad
    have hcont2 := continuous_scatNormalIntegrand_comp hF hκmin (fun t => (hbend t).1)
      continuous_fst continuous_snd u
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hcont2 0 (2 * Real.pi)
  have hQ_int : Integrable (fun ν : E3 =>
      scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    have h := (integrable_prod_scatNormal hF hκmin hbend u).integral_prod_left
    refine h.congr (.of_forall fun ν => ?_)
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp only [scatNormalQuad, intervalIntegral.integral_of_le h2pi_nn]
  have hQ_ae : (fun ν : E3 =>
      scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ν =>
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity) hQ_int).1 hQ_eq
  have hQ_all : ∀ ν : E3,
      scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν) = 0 :=
    fun ν => congrFun (MeasureTheory.Measure.eq_of_ae_eq hQ_ae hQ_cont continuous_const) ν
  have hF0 : ∀ (i : Fin 6) (ν : E3), 𝓕 (u i : E3 → ℂ) ν = 0 := by
    intro i ν
    have hU0 : 𝓕 (u 0 : E3 → ℂ) ν = 0 := by
      have : (u 0 : E3 → ℂ) = 0 := funext hng0
      rw [this]; change ∫ x : E3, Real.fourierChar (-inner ℝ x ν) • (0 : ℂ) = 0; simp
    have hU3 : 𝓕 (u 3 : E3 → ℂ) ν = 0 := by
      have : (u 3 : E3 → ℂ) = 0 := funext hng3
      rw [this]; change ∫ x : E3, Real.fourierChar (-inner ℝ x ν) • (0 : ℂ) = 0; simp
    have hU4 : 𝓕 (u 4 : E3 → ℂ) ν = 0 := by
      have : (u 4 : E3 → ℂ) = 0 := funext hng4
      rw [this]; change ∫ x : E3, Real.fourierChar (-inner ℝ x ν) • (0 : ℂ) = 0; simp
    have hray0 : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
          (fun j => 𝓕 (u j : E3 → ℂ) ν) = 0 := by
      have hcθ := continuous_scatNormalIntegrand_comp hF hκmin (fun t => (hbend t).1)
        (continuous_const (y := ν)) continuous_id u
      intro θ hθ
      have h0 : (1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
          Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
              2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
          ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
            (fun j => 𝓕 (u j : E3 → ℂ) ν)‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < (1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
            Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
                2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
                ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) *
            ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
              (fun j => 𝓕 (u j : E3 → ℂ) ν)‖ ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hne)
        have hint_pos : 0 < scatNormalQuad F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (fun j => 𝓕 (u j : E3 → ℂ) ν) :=
          intervalIntegral.integral_pos (by positivity) hcθ.continuousOn
            (fun t _ => by positivity) ⟨θ, hθ, hpos⟩
        linarith [hQ_all ν]
      have hcoeff : 0 < (1 / ‖zParam F (2 * Real.pi * ν 0)‖) *
          Real.exp (-(F * (2 * Real.pi * ν 1 * Real.cos θ +
              2 * Real.pi * ν 2 * Real.sin θ) ^ 2) /
            (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
              ‖zParam F (2 * Real.pi * ν 0)‖ ^ 2)) := by
        have := norm_zParam_pos hF (2 * Real.pi * ν 0)
        positivity
      have hsq0 : ‖rayEval F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) θ
          (fun j => 𝓕 (u j : E3 → ℂ) ν)‖ ^ 2 = 0 :=
        (mul_eq_zero.1 h0).resolve_left hcoeff.ne'
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    have hθ0 := hray0 0 ⟨le_rfl, by positivity⟩
    have hθ1 := hray0 (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hθ2 := hray0 (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hU1 : 𝓕 (u 1 : E3 → ℂ) ν = 0 := by
      simpa [rayEval, rayVec, hU0, hU3, hU4] using hθ0
    have hU2 : 𝓕 (u 2 : E3 → ℂ) ν = 0 := by
      simpa [rayEval, rayVec, hU0, hU3, hU4] using hθ1
    have hU5 : 𝓕 (u 5 : E3 → ℂ) ν = 0 := by
      simp only [rayEval, rayVec, hU0, hU1, hU2, hU3, hU4, mul_zero, zero_add, add_zero] at hθ2
      have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
      have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
      rw [hcos, hsin] at hθ2
      have hprod : ((Real.sqrt 2 : ℝ) : ℂ) *
          ((Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) : ℝ) : ℂ) ≠ 0 := by
        have hpos : 0 < Real.sqrt 2 * (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) := by positivity
        exact_mod_cast hpos.ne'
      exact (mul_eq_zero.1 hθ2).resolve_left hprod
    fin_cases i
    · exact hU0
    · exact hU1
    · exact hU2
    · exact hU3
    · exact hU4
    · exact hU5
  intro i x
  have hFz : 𝓕 (u i : E3 → ℂ) = 0 := funext (hF0 i)
  have hinv := congrFun ((u i).continuous.fourierInv_fourier_eq (u i).integrable
    (by rw [hFz]; exact integrable_zero _ _ _)) x
  rw [← hinv, hFz]
  rw [Real.fourierInv_eq]
  simp

end MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D
