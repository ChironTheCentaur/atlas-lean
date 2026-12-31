/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D

/-!
# Frozen Curved 3D Scattering Tensor Normal Kernel & Operator Interface (`BR-T3-SCAT-2b`)

This module extends `ScatteringTensorSymbol3D` (`BR-T3-SCAT-1`, PR `#1669`) and
`ScatteringTensorFrozenOp3D` (`BR-T3-SCAT-2`, PR `#1677`) with the explicit Hermitian symbol
matrix operator `a_F(ζ)`, the closed-form physical-space convolution kernel `K_{ij}(Δ)` of the
frozen curved normal operator `N_frozen = B_F^* χ² B_F`, its exponential-singular decay and
gradient bounds, its exact Fourier transform, and the operator-level `L² ↔ H¹_F` equivalence
required by downstream freezing/perturbation and collar modules (`BR-T3-SCAT-3..6`).

## Main results

* `inner6_scatFullOpSym_hermitian` and `inner6_scatFullOpSym_self`: exact Hermitian symmetry and
  quadratic form identity `⟨u, a_F(ζ) u⟩ = scatNormalQuadWeighted(ζ, u) + gaugePenalty(ζ, u)`
  for `a_F(ζ) = a_N(ζ) + ⟨ζ⟩^{-3} d_F^{curv}(ζ) div_F^{curv}(ζ)`.
* `scatFullOpSym_lower_bound` and `scatFullOpSym_upper_bound`: uniform optimal **Order `-1`**
  two-sided symbol operator bounds
  `(c / ⟨ζ⟩)² ‖u‖² ≤ ‖a_F(ζ) u‖² ≤ (C / ⟨ζ⟩)² ‖u‖²`
  for all `(ξ, e₁, e₂) ∈ ℝ³` and all anisotropic strictly convex bends `κ_min ≤ κ(ω) ≤ κ_max`.
* `frozenNormalKernel` and `frozenNormalKernel_neg`: explicit closed-form real physical-space
  kernel `K_{ij}(Δ)` with exact transpose reflection symmetry `K_{ij}(-Δ) = K_{ji}(Δ)`.
* `abs_frozenNormalKernel_le` and `norm_fderiv_frozenNormalKernel_le`: uniform exponential-singular
  estimates for every `Δ ≠ 0` (including the `Δ' = 0, Δ₀ ≠ 0` axis where `K_{ij}` vanishes to
  infinite order and has Fréchet derivative `0`):
  `|K_{ij}(Δ)| ≤ C e^{-(F/4) ‖Δ‖} / ‖Δ‖²` and `‖Df(K_{ij})(Δ)‖ ≤ C e^{-(F/4) ‖Δ‖} / ‖Δ‖³`.
* `integrable_frozenNormalKernel`: `K_{ij} ∈ L¹(ℝ³)`.
* `fourier_frozenNormalKernel` and `fourier_frozenNormalOp`: exact Fourier multiplier formula
  `∫ K_{ij}(Δ) e^{2π i ⟨Δ, ν⟩} dΔ = a_N(2π ν)_{ij}` and
  `𝓕 (N_frozen u)_i(ν) = a_N(2π ν) (𝓕 u(ν))_i`.
* `frozenNormalOp_plancherel_eq_frozenNormalForm`: exact physical-space identification
  `⟨u, N_frozen u⟩_{L²} = frozenNormalForm F a₁ a₂ b χ u`, certifying `N_frozen = B_F^* χ² B_F`.
* `frozenFullOp_l2_h1_equiv` and `frozenNormalOp_solenoidal_l2_h1_equiv`: uniform operator-level
  two-sided `L² ↔ H¹_F` equivalence for `A_F = N_frozen + d_F^{curv} M div_F^{curv}` and for
  `N_frozen` restricted to solenoidal tensors (`div_F^{curv} u = 0`).

## Honest scope

This module develops the frozen-coefficient `x = 0` translation-invariant normal operator
`N_frozen = B_F^* χ² B_F` and its full gauge-augmented Order `-1` elliptic operator
`A_F = N_frozen + d_F^{curv} M div_F^{curv}` on `ℝ³` for general anisotropic convex bends
`(a₁, a₂, b)`. It provides the exact kernel decay, Fourier multiplier, and `L² ↔ H¹_F` interface
used by variable-coefficient freezing error, nested Dirichlet collar localization, and curved
shell layer-stripping modules (`BR-T3-SCAT-3..6`), which remain separate downstream modules.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

open Real MeasureTheory Set Filter FourierTransform
open scoped Topology SchwartzMap
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenOp3D

/-! ## Section 1: Hermitian Symbol Operator `a_F(ζ)` & Order `-1` Bounds -/

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h

private lemma abs_le_one_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    |x| ≤ 1 ∧ |y| ≤ 1 :=
  ⟨abs_le.2 ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩,
   abs_le.2 ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩⟩

private lemma abs_le_of_sq_le_sq {x r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) : |x| ≤ r :=
  abs_le.2 ⟨by nlinarith, by nlinarith⟩

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq hb h)

lemma norm_sq_apply_le_normSq6 (u : Fin 6 → ℂ) (i : Fin 6) :
    ‖u i‖ ^ 2 ≤ normSq6 u := by
  unfold normSq6
  have h0 := sq_nonneg ‖u 0‖; have h1 := sq_nonneg ‖u 1‖; have h2 := sq_nonneg ‖u 2‖
  have h3 := sq_nonneg ‖u 3‖; have h4 := sq_nonneg ‖u 4‖; have h5 := sq_nonneg ‖u 5‖
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith
  | 3 => linarith
  | 4 => linarith
  | 5 => linarith

private lemma abs_le_one_add_sq (t : ℝ) : |t| ≤ 1 + t ^ 2 := by
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

private lemma single_le_three_sum3 {c a b d : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) : c * a ≤ 3 * c * (a + b + d) := by nlinarith

private lemma continuous_zParam_coord (F : ℝ) :
    Continuous (fun ν : E3 => zParam F (2 * Real.pi * ν 0)) := by
  have h : (fun ν : E3 => zParam F (2 * Real.pi * ν 0)) =
      fun ν => (F : ℂ) - ((2 * Real.pi * ν 0 : ℝ) : ℂ) * Complex.I := by
    funext ν; apply Complex.ext <;> simp [zParam]
  rw [h]
  fun_prop

private noncomputable def coordCLM (k : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

private lemma coordCLM_apply (k : Fin 3) (x : E3) : coordCLM k x = x k := rfl

private lemma hasFDerivAt_coord (k : Fin 3) (x : E3) :
    HasFDerivAt (fun y : E3 => y k) (coordCLM k) x :=
  (coordCLM k).hasFDerivAt

private lemma norm_coordCLM (k : Fin 3) : ‖coordCLM k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, coordCLM_apply]
  exact PiLp.norm_apply_le x k

private lemma hasFDerivAt_sq_real {f : E3 → ℝ} {df : E3 →L[ℝ] ℝ} {x : E3}
    (hf : HasFDerivAt f df x) :
    HasFDerivAt (fun y => f y ^ 2) ((2 * f x) • df) x := by
  have h := hf.mul hf
  have hfn : (fun y => f y ^ 2) = (fun y => f y * f y) := by funext y; exact sq (f y)
  rw [hfn]
  convert h using 1
  ext v
  simp only [smul_apply, add_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_sqrt_real {f : E3 → ℝ} {df : E3 →L[ℝ] ℝ} {x : E3}
    (hf : HasFDerivAt f df x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y => Real.sqrt (f y)) ((1 / (2 * Real.sqrt (f x))) • df) x :=
  (Real.hasDerivAt_sqrt hx).comp_hasFDerivAt x hf

lemma integrable_sum_fin6 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : Fin 6 → α → E} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => ∑ i : Fin 6, f i x) μ := by
  simp only [Fin.sum_univ_six]
  exact (((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).add (hf 4)).add (hf 5)

lemma integral_sum_fin6 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fin 6 → α → E} (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, (∑ i : Fin 6, f i x) ∂μ = ∑ i : Fin 6, ∫ x, f i x ∂μ := by
  simp only [Fin.sum_univ_six]
  have h01 : Integrable (fun x => f 0 x + f 1 x) μ := (hf 0).add (hf 1)
  have h02 : Integrable (fun x => f 0 x + f 1 x + f 2 x) μ := h01.add (hf 2)
  have h03 : Integrable (fun x => f 0 x + f 1 x + f 2 x + f 3 x) μ := h02.add (hf 3)
  have h04 : Integrable (fun x => f 0 x + f 1 x + f 2 x + f 3 x + f 4 x) μ := h03.add (hf 4)
  rw [integral_add h04 (hf 5), integral_add h03 (hf 4), integral_add h02 (hf 3),
    integral_add h01 (hf 2), integral_add (hf 0) (hf 1)]

private lemma continuous_sum_fin6 {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {f : Fin 6 → α → E} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin 6, f i x) := by
  simp only [Fin.sum_univ_six]
  exact (((((hf 0).add (hf 1)).add (hf 2)).add (hf 3)).add (hf 4)).add (hf 5)

private lemma continuous_sum_fin3 {α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {f : Fin 3 → α → E} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => ∑ i : Fin 3, f i x) := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

private lemma kernel_poly_prod_le (u kr : ℝ) :
    (2 * (1 + (u - kr) ^ 2)) * (2 * (1 + (u + kr) ^ 2)) ≤ 48 * (1 + u ^ 4 + kr ^ 4) := by
  have h1 : (u - kr) ^ 2 ≤ 2 * (u ^ 2 + kr ^ 2) := by nlinarith [sq_nonneg (u + kr)]
  have h2 : (u + kr) ^ 2 ≤ 2 * (u ^ 2 + kr ^ 2) := by nlinarith [sq_nonneg (u - kr)]
  have h3 : (1 + 2 * (u ^ 2 + kr ^ 2)) ^ 2 ≤ 12 * (1 + u ^ 4 + kr ^ 4) := by
    have hid : 12 * (1 + u ^ 4 + kr ^ 4) - (1 + 2 * (u ^ 2 + kr ^ 2)) ^ 2 =
        4 * (u ^ 2 - kr ^ 2) ^ 2 + 4 * (u ^ 2 - 1 / 2) ^ 2 +
        4 * (kr ^ 2 - 1 / 2) ^ 2 + 9 := by ring
    have hpos : 0 ≤ 4 * (u ^ 2 - kr ^ 2) ^ 2 + 4 * (u ^ 2 - 1 / 2) ^ 2 +
        4 * (kr ^ 2 - 1 / 2) ^ 2 + 9 := by positivity
    linarith
  have h4 : (2 * (1 + (u - kr) ^ 2)) * (2 * (1 + (u + kr) ^ 2)) ≤
      4 * (1 + 2 * (u ^ 2 + kr ^ 2)) ^ 2 := by nlinarith
  linarith

private lemma kernel_E_poly_le {u kr κ_max E : ℝ} (hκmax : 0 < κ_max) (hE : 0 ≤ E)
    (hu2 : u ^ 2 ≤ 2 * κ_max * E) (hkr2 : kr ^ 2 ≤ 2 * κ_max * E) :
    (1 + u ^ 2) * (2 * (1 + (u - kr) ^ 2)) * (2 * (1 + (u + kr) ^ 2)) ≤
      256 * (1 + 2 * κ_max) ^ 3 * (1 + E ^ 3) := by
  set K_E : ℝ := 1 + 2 * κ_max
  have hKE : 1 ≤ K_E := by dsimp only [K_E]; linarith
  have h1 : 1 + u ^ 2 ≤ K_E * (1 + E) := by dsimp only [K_E]; nlinarith
  have h2 : 1 + (u - kr) ^ 2 ≤ 4 * K_E * (1 + E) := by
    have : (u - kr) ^ 2 ≤ 2 * (u ^ 2 + kr ^ 2) := by nlinarith [sq_nonneg (u + kr)]
    dsimp only [K_E]; nlinarith
  have h3 : 1 + (u + kr) ^ 2 ≤ 4 * K_E * (1 + E) := by
    have : (u + kr) ^ 2 ≤ 2 * (u ^ 2 + kr ^ 2) := by nlinarith [sq_nonneg (u - kr)]
    dsimp only [K_E]; nlinarith
  have hcube : (1 + E) ^ 3 ≤ 4 * (1 + E ^ 3) := by
    have hid : 4 * (1 + E ^ 3) - (1 + E) ^ 3 = 3 * (1 + E) * (E - 1) ^ 2 := by ring
    have hpos : 0 ≤ 3 * (1 + E) * (E - 1) ^ 2 := by positivity
    linarith
  have ha : 2 * (1 + (u - kr) ^ 2) ≤ 8 * K_E * (1 + E) := by linarith
  have hb : 2 * (1 + (u + kr) ^ 2) ≤ 8 * K_E * (1 + E) := by linarith
  have h12 := mul_le_mul h1 ha (by positivity) (by positivity)
  have h123 := mul_le_mul h12 hb (by positivity) (by positivity)
  have hmul : (1 + u ^ 2) * (2 * (1 + (u - kr) ^ 2)) * (2 * (1 + (u + kr) ^ 2)) ≤
      64 * K_E ^ 3 * (1 + E) ^ 3 := by linarith
  nlinarith [show 0 ≤ K_E ^ 3 by positivity]

private lemma hasFDerivAt_div_real {f g : E3 → ℝ} {df dg : E3 →L[ℝ] ℝ} {x : E3}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((1 / g x ^ 2) • (g x • df - f x • dg)) x := by
  have hinv : HasFDerivAt (fun y => (g y)⁻¹) (-(g x ^ 2)⁻¹ • dg) x :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt x hg
  have hmul := hf.mul hinv
  have hfn : (fun y => f y / g y) = (fun y => f y * (g y)⁻¹) := by
    funext y; exact div_eq_mul_inv _ _
  rw [hfn]
  convert hmul using 1
  ext v
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  field_simp [hg0]
  ring

private lemma hasFDerivAt_div_const_real {f : E3 → ℝ} {df : E3 →L[ℝ] ℝ} {x : E3}
    (hf : HasFDerivAt f df x) (c : ℝ) :
    HasFDerivAt (fun y => f y / c) ((1 / c) • df) x := by
  have h := hf.mul_const c⁻¹
  have hfn : (fun y => f y / c) = (fun y => f y * c⁻¹) := by funext y; exact div_eq_mul_inv _ _
  rw [hfn]
  convert h using 1
  ext v
  simp

/-- Standard Hermitian inner product `∑ i, conj(u i) * v i` on `ℂ⁶`. -/
def inner6 (u v : Fin 6 → ℂ) : ℂ :=
  ∑ i : Fin 6, starRingEnd ℂ (u i) * v i

/-- Standard Hermitian inner product `∑ j, conj(a j) * b j` on `ℂ³`. -/
def inner3 (a b : Fin 3 → ℂ) : ℂ :=
  ∑ j : Fin 3, starRingEnd ℂ (a j) * b j

lemma inner6_self (u : Fin 6 → ℂ) : inner6 u u = ((normSq6 u : ℝ) : ℂ) := by
  unfold inner6 normSq6
  simp only [Fin.sum_univ_six, Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow]

lemma inner3_self (a : Fin 3 → ℂ) : inner3 a a = ((normSq3 a : ℝ) : ℂ) := by
  unfold inner3 normSq3
  simp only [Fin.sum_univ_three, Complex.conj_mul', Complex.ofReal_add, Complex.ofReal_pow]

lemma inner6_conj_symm (u v : Fin 6 → ℂ) :
    starRingEnd ℂ (inner6 u v) = inner6 v u := by
  unfold inner6
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

lemma norm_inner6_le (u v : Fin 6 → ℂ) :
    ‖inner6 u v‖ ≤ Real.sqrt (normSq6 u) * Real.sqrt (normSq6 v) := by
  have htri : ‖inner6 u v‖ ≤ ∑ i : Fin 6, ‖u i‖ * ‖v i‖ := by
    unfold inner6
    calc ‖∑ i : Fin 6, starRingEnd ℂ (u i) * v i‖
        ≤ ∑ i : Fin 6, ‖starRingEnd ℂ (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin 6, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_conj]
  have hcs : (∑ i : Fin 6, ‖u i‖ * ‖v i‖) ^ 2 ≤
      (∑ i : Fin 6, ‖u i‖ ^ 2) * (∑ i : Fin 6, ‖v i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have hu : ∑ i : Fin 6, ‖u i‖ ^ 2 = normSq6 u := by
    unfold normSq6; simp [Fin.sum_univ_six]
  have hv : ∑ i : Fin 6, ‖v i‖ ^ 2 = normSq6 v := by
    unfold normSq6; simp [Fin.sum_univ_six]
  rw [hu, hv] at hcs
  have hsum_nn : 0 ≤ ∑ i : Fin 6, ‖u i‖ * ‖v i‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : ∑ i : Fin 6, ‖u i‖ * ‖v i‖ ≤ Real.sqrt (normSq6 u) * Real.sqrt (normSq6 v) := by
    rw [← Real.sqrt_mul (normSq6_nonneg u)]
    exact Real.le_sqrt_of_sq_le hcs
  exact htri.trans hle

private lemma normSq6_add_le (u v : Fin 6 → ℂ) :
    normSq6 (fun i => u i + v i) ≤ 2 * (normSq6 u + normSq6 v) := by
  have h1 : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := fun x y => by
    have h := norm_add_le x y
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x + y)]
  unfold normSq6
  linarith [h1 (u 0) (v 0), h1 (u 1) (v 1), h1 (u 2) (v 2),
    h1 (u 3) (v 3), h1 (u 4) (v 4), h1 (u 5) (v 5)]

private lemma bend_coeff_bounds_local {a₁ a₂ b κ_max : ℝ}
    (hbend : ∀ θ : ℝ, 0 ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    |a₁| ≤ κ_max ∧ |a₂| ≤ κ_max ∧ |b| ≤ κ_max := by
  have h0 := hbend 0
  have h90 := hbend (Real.pi / 2)
  have h45 := hbend (Real.pi / 4)
  have hm45 := hbend (-(Real.pi / 4))
  simp only [bendForm, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_neg, Real.sin_neg] at h0 h90 h45 hm45
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hmul2 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [← sq, hsq2]
  have ha1_lo : 0 ≤ a₁ := by linarith
  have ha1_hi : a₁ ≤ κ_max := by linarith
  have ha2_lo : 0 ≤ a₂ := by linarith
  have ha2_hi : a₂ ≤ κ_max := by linarith
  have h45_v : (a₁ + a₂) / 2 + b = a₁ * (Real.sqrt 2 / 2) ^ 2 +
      2 * b * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + a₂ * (Real.sqrt 2 / 2) ^ 2 := by
    rw [hsq2, mul_assoc (2 * b), hmul2]; ring
  have hm45_v : (a₁ + a₂) / 2 - b = a₁ * (Real.sqrt 2 / 2) ^ 2 +
      2 * b * (Real.sqrt 2 / 2) * -(Real.sqrt 2 / 2) + a₂ * (-(Real.sqrt 2 / 2)) ^ 2 := by
    rw [neg_sq, hsq2, mul_neg, mul_assoc (2 * b), hmul2]; ring
  have hb_hi : b ≤ κ_max := by linarith [h45.2, h45_v]
  have hb_lo : -κ_max ≤ b := by linarith [hm45.2, hm45_v]
  exact ⟨abs_le.2 ⟨by linarith, ha1_hi⟩, abs_le.2 ⟨by linarith, ha2_hi⟩, abs_le.2 ⟨hb_lo, hb_hi⟩⟩

/-- `(i, j)` matrix entry of the weighted frozen curved scattering normal symbol `a_N(ζ)`. -/
noncomputable def scatNormalMatSym (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ) (i j : Fin 6) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
      (1 / ‖zParam F ξ‖) *
      Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
        (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
      starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j

/-- Weighted frozen normal principal symbol linear operator `a_N(ζ) : ℂ⁶ → ℂ⁶`. -/
noncomputable def scatNormalOpSym (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ)
    (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun i => ∑ j : Fin 6, scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ w i j * u j

/-- Order `-1` solenoidal gauge-penalty symbol operator
`a_G(ζ) = ⟨ζ⟩^{-3} d_F^{curv}(ζ) div_F^{curv}(ζ) : ℂ⁶ → ℂ⁶`. -/
noncomputable def scatGaugeOpSym (F a₁ a₂ b ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun i =>
    ((1 / Real.sqrt (‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2) ^ 3 : ℝ) : ℂ) *
      dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) i

/-- Full Order `-1` Hermitian symbol operator `a_F(ζ) = a_N(ζ) + a_G(ζ) : ℂ⁶ → ℂ⁶`. -/
noncomputable def scatFullOpSym (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ)
    (u : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun i => scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u i + scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u i

lemma continuous_scatNormalMat_integrand {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ} (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (i j : Fin 6) :
    Continuous (fun θ : ℝ =>
      ((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
        (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
        starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) := by
  have hzp : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hbne : ∀ θ : ℝ, 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2 ≠ 0 :=
    fun θ => (mul_pos (mul_pos two_pos (lt_of_lt_of_le hκmin (hbend θ))) (sq_pos_of_pos hzp)).ne'
  have hwt : Continuous (fun θ : ℝ =>
      w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2))) :=
    (hw_cont.mul continuous_const).mul (Real.continuous_exp.comp
      ((continuous_const.mul ((continuous_const.mul Real.continuous_cos
        |>.add (continuous_const.mul Real.continuous_sin)).pow 2)).neg.div
        ((continuous_const.mul hbc).mul continuous_const) hbne))
  have hray : ∀ k : Fin 6, Continuous (fun θ : ℝ => rayVec F a₁ a₂ b ξ e₁ e₂ θ k) := fun k => by
    fin_cases k <;> (unfold rayVec bendForm; dsimp only; fun_prop)
  exact ((Complex.continuous_ofReal.comp hwt).mul (Complex.continuous_conj.comp (hray i))).mul
    (hray j)

/-- Exact conjugate symmetry of `scatNormalMatSym`: `conj(a_N(ζ)_{ij}) = a_N(ζ)_{ji}`. -/
theorem scatNormalMatSym_conj_symm (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ) (i j : Fin 6) :
    starRingEnd ℂ (scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ w i j) =
      scatNormalMatSym F a₁ a₂ b ξ e₁ e₂ w j i := by
  unfold scatNormalMatSym
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Exact Hermitian symmetry of `scatNormalOpSym`. -/
theorem inner6_scatNormalOpSym_hermitian (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ)
    (u v : Fin 6 → ℂ) :
    inner6 v (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u) =
      starRingEnd ℂ (inner6 u (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w v)) := by
  unfold inner6 scatNormalOpSym
  simp only [map_sum, map_mul, Finset.mul_sum, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [scatNormalMatSym_conj_symm]
  ring

/-- Exact Hermitian symmetry of `scatGaugeOpSym`. -/
theorem inner6_scatGaugeOpSym_hermitian (F a₁ a₂ b ξ e₁ e₂ : ℝ) (u v : Fin 6 → ℂ) :
    inner6 v (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u) =
      starRingEnd ℂ (inner6 u (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ v)) := by
  set α : ℝ := 1 / Real.sqrt (‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2) ^ 3
  have hstep : ∀ x y : Fin 6 → ℂ,
      inner6 x (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ y) =
        (α : ℂ) * inner3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ x)
          (divScatCurved F a₁ a₂ b ξ e₁ e₂ y) := by
    intro x y
    unfold inner6 inner3 scatGaugeOpSym
    have hpull : (∑ i : Fin 6, starRingEnd ℂ (x i) *
        ((α : ℂ) * dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ y) i)) =
        (α : ℂ) * ∑ i : Fin 6, starRingEnd ℂ (x i) *
          dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ y) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hpull]
    congr 1
    have hadj := congrArg (starRingEnd ℂ)
      (inner_dScatCurved_eq_inner_divScatCurved F a₁ a₂ b ξ e₁ e₂
        (divScatCurved F a₁ a₂ b ξ e₁ e₂ y) x)
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hadj
    calc ∑ i : Fin 6, starRingEnd ℂ (x i) *
            dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ y) i
        = ∑ i : Fin 6, dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ y) i *
            starRingEnd ℂ (x i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ j : Fin 3, divScatCurved F a₁ a₂ b ξ e₁ e₂ y j *
            starRingEnd ℂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ x j) := hadj
      _ = ∑ j : Fin 3, starRingEnd ℂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ x j) *
            divScatCurved F a₁ a₂ b ξ e₁ e₂ y j := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hstep v u, hstep u v, map_mul, Complex.conj_ofReal]
  congr 1
  unfold inner3
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Exact Hermitian symmetry of the full Order `-1` symbol operator `a_F(ζ)`. -/
theorem inner6_scatFullOpSym_hermitian (F a₁ a₂ b ξ e₁ e₂ : ℝ) (w : ℝ → ℝ)
    (u v : Fin 6 → ℂ) :
    inner6 v (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ w u) =
      starRingEnd ℂ (inner6 u (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ w v)) := by
  have hsplit : ∀ x y : Fin 6 → ℂ,
      inner6 x (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ w y) =
        inner6 x (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w y) +
          inner6 x (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ y) := by
    intro x y
    unfold inner6 scatFullOpSym
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit v u, hsplit u v, map_add,
    inner6_scatNormalOpSym_hermitian, inner6_scatGaugeOpSym_hermitian]

/-- Exact quadratic form identity for `scatNormalOpSym`:
`⟨u, a_N(ζ) u⟩ = scatNormalQuadWeighted(ζ, w, u)`. -/
theorem inner6_scatNormalOpSym_self {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ} (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (u : Fin 6 → ℂ) :
    inner6 u (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u) =
      ((scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w u : ℝ) : ℂ) := by
  have hint : ∀ i j : Fin 6, IntervalIntegrable (fun θ : ℝ =>
      ((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
        starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j)
      volume 0 (2 * Real.pi) := fun i j =>
    (continuous_scatNormalMat_integrand hF hκmin hbend hw_cont i j).intervalIntegrable _ _
  have h1 : inner6 u (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∑ i : Fin 6, ∑ j : Fin 6,
          starRingEnd ℂ (u i) *
            (((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
              Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
              starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
            u j := by
    unfold inner6 scatNormalOpSym scatNormalMatSym
    have hterm_int : ∀ i j : Fin 6, IntegrableOn (fun θ : ℝ =>
        starRingEnd ℂ (u i) *
          (((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
          u j) (Set.Ioc 0 (2 * Real.pi)) volume := fun i j => by
      have h0 := (((hint i j).1.const_mul (starRingEnd ℂ (u i))).mul_const (u j))
      refine h0.congr (.of_forall fun θ => ?_); ring
    have hinner : ∀ i : Fin 6,
        starRingEnd ℂ (u i) * ∑ j : Fin 6, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) * u j =
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑ j : Fin 6,
          starRingEnd ℂ (u i) *
            (((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
              Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
              starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
            u j := by
      intro i
      rw [Finset.mul_sum, integral_sum_fin6 fun j => hterm_int i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← integral_mul_const, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_; ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_sum_fin6 fun i => integrable_sum_fin6 fun j => hterm_int i j]
  rw [h1]
  unfold scatNormalQuadWeighted
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hfac :
      (∑ i : Fin 6, ∑ j : Fin 6,
        starRingEnd ℂ (u i) *
          (((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j) *
          u j) =
      ((w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) * (1 / ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
        (starRingEnd ℂ (rayEval F a₁ a₂ b ξ e₁ e₂ θ u) * rayEval F a₁ a₂ b ξ e₁ e₂ θ u) := by
    unfold rayEval
    simp only [Fin.sum_univ_six, map_add, map_mul]
    ring
  rw [hfac, Complex.conj_mul']
  push_cast
  ring

/-- Exact quadratic form identity for `scatGaugeOpSym`:
`⟨u, a_G(ζ) u⟩ = gaugePenalty(ζ, u)`. -/
theorem inner6_scatGaugeOpSym_self (F a₁ a₂ b ξ e₁ e₂ : ℝ) (u : Fin 6 → ℂ) :
    inner6 u (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u) =
      ((gaugePenalty F a₁ a₂ b ξ e₁ e₂ u : ℝ) : ℂ) := by
  set α : ℝ := 1 / Real.sqrt (‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2) ^ 3
  unfold inner6 scatGaugeOpSym gaugePenalty
  have hpull : (∑ i : Fin 6, starRingEnd ℂ (u i) *
      ((α : ℂ) * dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) i)) =
      (α : ℂ) * ∑ i : Fin 6, starRingEnd ℂ (u i) *
        dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; ring
  rw [hpull, Complex.ofReal_mul]
  congr 1
  have hadj := congrArg (starRingEnd ℂ)
    (inner_dScatCurved_eq_inner_divScatCurved F a₁ a₂ b ξ e₁ e₂
      (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) u)
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hadj
  calc ∑ i : Fin 6, starRingEnd ℂ (u i) *
          dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) i
      = ∑ i : Fin 6, dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) i *
          starRingEnd ℂ (u i) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ j : Fin 3, divScatCurved F a₁ a₂ b ξ e₁ e₂ u j *
          starRingEnd ℂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u j) := hadj
    _ = inner3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) := by
        unfold inner3; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ((normSq3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) : ℝ) : ℂ) := inner3_self _

/-- Exact quadratic form identity for the full symbol operator `a_F(ζ) = a_N(ζ) + a_G(ζ)`. -/
theorem inner6_scatFullOpSym_self {F κ_min a₁ a₂ b ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {w : ℝ → ℝ} (hw_cont : Continuous (fun θ : ℝ => w (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))))
    (u : Fin 6 → ℂ) :
    inner6 u (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ w u) =
      ((scatNormalQuadWeighted F a₁ a₂ b ξ e₁ e₂ w u +
        gaugePenalty F a₁ a₂ b ξ e₁ e₂ u : ℝ) : ℂ) := by
  have hsplit : inner6 u (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ w u) =
      inner6 u (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ w u) +
        inner6 u (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u) := by
    unfold inner6 scatFullOpSym; simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, inner6_scatNormalOpSym_self hF hκmin hbend hw_cont,
    inner6_scatGaugeOpSym_self, Complex.ofReal_add]

private lemma continuous_scatChiWeight_bend {F κ_min a₁ a₂ b S : ℝ}
    (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    Continuous (fun θ : ℝ =>
      scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hbne : ∀ θ : ℝ, bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≠ 0 :=
    fun θ => (lt_of_lt_of_le hκmin (hbend θ)).ne'
  have h2bne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
    fun p => mul_ne_zero two_ne_zero (hbne p.1)
  have hjoint : Continuous (fun p : ℝ × ℝ =>
      χ p.2 ^ 2 * Real.exp
        (F * p.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)))) :=
    ((hχ_cont.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_snd.pow 2)).div
        (continuous_const.mul (hbc.comp continuous_fst)) h2bne))
  unfold scatChiWeight
  exact (continuous_const.div hbc hbne).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-S) S)

/-- **Order `-1` Singular-Value Lower Bound for `a_F(ζ)`**:
`σ_min(a_F(ζ)) ≥ c / ⟨ζ⟩` uniformly across all `(ξ, e₁, e₂) ∈ ℝ³` and all anisotropic strictly
convex bends `κ_min ≤ κ(ω) ≤ κ_max`. -/
theorem scatFullOpSym_lower_bound
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ c > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        (c / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u ≤
          normSq6 (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u) := by
  obtain ⟨c, hc, hcoer⟩ :=
    scattering_tensor_symbol_chiWeighted_order_minus_one_coercive hF hκmin hκle hS hχ_cont hχ_pos
  refine ⟨c, hc, fun a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  set Au : Fin 6 → ℂ := scatFullOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u
  have hw_cont := continuous_scatChiWeight_bend (F := F) (S := S) hκmin (fun θ => (hbend θ).1)
    hχ_cont
  have hQ := hcoer a₁ a₂ b ξ e₁ e₂ hbend u
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hinner := inner6_scatFullOpSym_self (ξ := ξ) (e₁ := e₁) (e₂ := e₂)
    hF hκmin (fun θ => (hbend θ).1) hw_cont u
  have hcs := norm_inner6_le u Au
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg
    (le_trans (mul_nonneg (div_nonneg hc.le hR_pos.le) (normSq6_nonneg u)) hQ)] at hcs
  have h1 : (c / R) * normSq6 u ≤ Real.sqrt (normSq6 u) * Real.sqrt (normSq6 Au) :=
    hQ.trans hcs
  by_cases hu : normSq6 u = 0
  · rw [hu, mul_zero]; exact normSq6_nonneg Au
  · have hu_pos : 0 < normSq6 u := lt_of_le_of_ne (normSq6_nonneg u) (Ne.symm hu)
    have hsq_pos : 0 < Real.sqrt (normSq6 u) := Real.sqrt_pos.2 hu_pos
    have h2 : (c / R) * Real.sqrt (normSq6 u) ≤ Real.sqrt (normSq6 Au) := by
      have hmul : (c / R) * Real.sqrt (normSq6 u) * Real.sqrt (normSq6 u) ≤
          Real.sqrt (normSq6 Au) * Real.sqrt (normSq6 u) := by
        rw [mul_assoc, Real.mul_self_sqrt hu_pos.le, mul_comm (Real.sqrt (normSq6 Au))]
        exact h1
      exact le_of_mul_le_mul_right hmul hsq_pos
    have h3 : ((c / R) * Real.sqrt (normSq6 u)) ^ 2 ≤ (Real.sqrt (normSq6 Au)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, Real.sq_sqrt hu_pos.le, Real.sq_sqrt (normSq6_nonneg Au)] at h3
    exact h3

lemma pow_le_exp_mul (n : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x ^ n ≤ ((n : ℝ) / a) ^ n * Real.exp (a * x) := by
  cases n with
  | zero => simp [Real.one_le_exp (mul_nonneg ha.le hx)]
  | succ k =>
    have hn : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have h1 : a * x / (k + 1 : ℕ) ≤ Real.exp (a * x / (k + 1 : ℕ)) := by
      linarith [Real.add_one_le_exp (a * x / (k + 1 : ℕ))]
    have hpow : (a * x / (k + 1 : ℕ)) ^ (k + 1) ≤ Real.exp (a * x / (k + 1 : ℕ)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (k + 1)
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn.ne'] at hpow
    have halg : (a * x / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) =
        x ^ (k + 1) / (((k + 1 : ℕ) : ℝ) / a) ^ (k + 1) := by
      rw [← div_pow]; congr 1; field_simp [ha.ne', hn.ne']
    rw [halg, div_le_iff₀ (pow_pos (div_pos hn ha) _)] at hpow
    linarith [hpow]

private lemma integral_exp_neg_sin_sq_le {b : ℝ} (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) ≤
      2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by
  have hcont : Continuous (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) := by fun_prop
  have hi : ∀ u v : ℝ, IntervalIntegrable
      (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) volume u v :=
    fun u v => hcont.intervalIntegrable u v
  have hq1 : ∫ θ in (Real.pi / 2)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) Real.pi (a := 0) (b := Real.pi / 2)
    have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_zero, hsub] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub]
  have hhalf : ∫ θ in Real.pi..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-(b * Real.sin θ ^ 2)) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ => Real.exp (-(b * Real.sin θ ^ 2))) Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_add_pi, neg_sq]
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi 0 Real.pi) (hi Real.pi (2 * Real.pi)),
      hhalf, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2))
        (hi (Real.pi / 2) Real.pi), hq1]
    ring
  rw [hsplit]
  set c : ℝ := 4 * b / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have hjordan : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(b * Real.sin θ ^ 2)) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(c * θ ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hi 0 (Real.pi / 2))
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(c * θ ^ 2))).intervalIntegrable _ _)
      fun θ hθ => ?_
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hsin := Real.mul_le_sin hθ.1 hθ.2
    have hsq : (2 / Real.pi * θ) ^ 2 ≤ Real.sin θ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by positivity) hθ.1) hsin 2
    have hc_eq : c * θ ^ 2 = b * (2 / Real.pi * θ) ^ 2 := by
      dsimp only [c]; ring
    rw [hc_eq]
    exact mul_le_mul_of_nonneg_left hsq hb.le
  have hgauss_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-(c * θ ^ 2)) ≤
      (1 / 2) * Real.sqrt (Real.pi / c) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hG := integral_gaussian c
    have hintG : Integrable (fun x : ℝ => Real.exp (-c * x ^ 2)) :=
      integrable_exp_neg_mul_sq hc_pos
    have hIoi_eq : ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) =
        (1 / 2) * ∫ x : ℝ, Real.exp (-c * x ^ 2) := by
      have hneg : ∫ x in Iic (0 : ℝ), Real.exp (-c * x ^ 2) =
          ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
        have := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => Real.exp (-c * x ^ 2))
        simp only [neg_zero, neg_sq] at this
        exact this.symm
      have hsum : (∫ x in Iic (0 : ℝ), Real.exp (-c * x ^ 2)) +
          (∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2)) = ∫ x : ℝ, Real.exp (-c * x ^ 2) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hintG.integrableOn hintG.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
      linarith
    have hsub : ∫ x in Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-(c * x ^ 2)) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ 2) := by
      have hcongr : ∫ x in Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-(c * x ^ 2)) =
          ∫ x in Ioc (0 : ℝ) (Real.pi / 2), Real.exp (-c * x ^ 2) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_; ring_nf
      rw [hcongr]
      exact setIntegral_mono_set hintG.integrableOn (.of_forall fun _ => (Real.exp_pos _).le)
        (ae_of_all _ fun x hx => hx.1)
    linarith [hsub, hIoi_eq, hG]
  have hsqrt_eq : 4 * ((1 / 2) * Real.sqrt (Real.pi / c)) =
      Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by
    have hrew : Real.pi / c = Real.pi ^ 3 / (4 * b) := by
      dsimp only [c]; field_simp [Real.pi_ne_zero, hb.ne']
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]
    have hpi3 : Real.sqrt (Real.pi ^ 3) = Real.pi ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi 3, ← Real.rpow_mul Real.pi_pos.le]
      norm_num
    rw [hpi3]
    field_simp [Real.sqrt_ne_zero'.2 hb]
    ring
  have hpi_nn : 0 ≤ Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by positivity
  have h2 : Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b ≤ 2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b := by
    rw [mul_div_assoc]; linarith [hpi_nn]
  linarith [hsplit, hjordan, hgauss_le, hsqrt_eq, h2]

lemma integral_exp_neg_linear_sq_le {F κ_max ξ e₁ e₂ : ℝ}
    (hF : 0 < F) (hκmax : 0 < κ_max) :
    (1 / ‖zParam F ξ‖) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-(F / (4 * κ_max)) *
          ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2) ≤
      (2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt (F / (4 * κ_max)))) /
        Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  set zN : ℝ := ‖zParam F ξ‖
  set e : ℝ := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  set a : ℝ := F / (4 * κ_max)
  have hzN_pos : 0 < zN := norm_zParam_pos hF ξ
  have ha_pos : 0 < a := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = zN ^ 2 + e ^ 2 := by
    dsimp only [R, zN, e]
    rw [Real.sq_sqrt (by positivity), norm_sq_zParam, Real.sq_sqrt (by positivity)]
    ring
  by_cases he : e ≤ zN
  · have hR_le : R ≤ Real.sqrt 2 * zN := by
      have hsq : R ^ 2 ≤ (Real.sqrt 2 * zN) ^ 2 := by
        rw [hR_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [Real.sqrt_nonneg (e₁ ^ 2 + e₂ ^ 2)]
      exact le_of_sq_le_sq_nonneg (by positivity) hsq
    have hinv : 1 / zN ≤ Real.sqrt 2 / R := by
      rw [div_le_div_iff₀ hzN_pos hR_pos]; linarith
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2) ≤ 2 * Real.pi := by
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)
          ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by positivity)
              ((by fun_prop : Continuous fun θ : ℝ =>
                Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)).intervalIntegrable
                _ _) (intervalIntegrable_const) fun θ _ => ?_
            exact Real.exp_le_one_iff.2
              (by nlinarith [sq_nonneg ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN)])
        _ = 2 * Real.pi := by simp
    calc (1 / zN) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)
        ≤ (Real.sqrt 2 / R) * (2 * Real.pi) :=
          mul_le_mul hinv hint_le
            (intervalIntegral.integral_nonneg (by positivity) fun _ _ => (Real.exp_pos _).le)
            (by positivity)
      _ = 2 * Real.sqrt 2 * Real.pi / R := by ring
      _ ≤ 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          have hpos : 0 ≤ Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a := by positivity
          nlinarith [Real.sqrt_nonneg 2]
  · push Not at he
    have he_pos : 0 < e := lt_trans hzN_pos he
    have hR_le : R ≤ Real.sqrt 2 * e := by
      have hsq : R ^ 2 ≤ (Real.sqrt 2 * e) ^ 2 := by
        rw [hR_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [hzN_pos]
      exact le_of_sq_le_sq_nonneg (by positivity) hsq
    have hinv : 1 / e ≤ Real.sqrt 2 / R := by
      rw [div_le_div_iff₀ he_pos hR_pos]; linarith
    set ζ : ℂ := ⟨e₁, e₂⟩
    have hζ_norm : ‖ζ‖ = e := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ, e]; congr 1; ring
    set φ : ℝ := Complex.arg ζ
    have he1 : e₁ = e * Real.cos φ := by
      have h := Complex.cos_arg (show ζ ≠ 0 by intro h; rw [h, norm_zero] at hζ_norm; linarith)
      rw [hζ_norm] at h
      have hre : ζ.re = e₁ := rfl
      rw [hre] at h
      linarith [(eq_div_iff he_pos.ne').1 h]
    have he2 : e₂ = e * Real.sin φ := by
      have h := Complex.sin_arg ζ
      rw [hζ_norm] at h
      have him : ζ.im = e₂ := rfl
      rw [him] at h
      linarith [(eq_div_iff he_pos.ne').1 h]
    set b : ℝ := a * (e / zN) ^ 2
    have hb_pos : 0 < b := by positivity
    have hper : Function.Periodic (fun θ : ℝ =>
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2)) (2 * Real.pi) := by
      intro θ
      simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2)) := by
      have h1 := hper.intervalIntegral_add_eq (φ + Real.pi / 2) 0
      rw [zero_add] at h1
      have h2 := intervalIntegral.integral_comp_add_right
        (fun θ : ℝ => Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / zN) ^ 2))
        (φ + Real.pi / 2) (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) (φ + Real.pi / 2)] at h2
      rw [← h1, ← h2]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hlin : e₁ * Real.cos (θ + (φ + Real.pi / 2)) +
          e₂ * Real.sin (θ + (φ + Real.pi / 2)) = -e * Real.sin θ := by
        rw [he1, he2]
        have hc : Real.cos (θ + (φ + Real.pi / 2)) =
            Real.cos (θ + Real.pi / 2) * Real.cos φ - Real.sin (θ + Real.pi / 2) * Real.sin φ := by
          rw [show θ + (φ + Real.pi / 2) = (θ + Real.pi / 2) + φ by ring, Real.cos_add]
        have hs : Real.sin (θ + (φ + Real.pi / 2)) =
            Real.sin (θ + Real.pi / 2) * Real.cos φ + Real.cos (θ + Real.pi / 2) * Real.sin φ := by
          rw [show θ + (φ + Real.pi / 2) = (θ + Real.pi / 2) + φ by ring, Real.sin_add]
        rw [hc, hs, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
        have hcs := Real.cos_sq_add_sin_sq φ
        linear_combination -e * Real.sin θ * hcs
      rw [hlin]
      congr 1
      dsimp only [b]
      ring
    rw [hshift]
    have hbd := integral_exp_neg_sin_sq_le hb_pos
    have hsqrt_b : Real.sqrt b = Real.sqrt a * (e / zN) := by
      dsimp only [b]
      rw [Real.sqrt_mul ha_pos.le, Real.sqrt_sq (by positivity)]
    have hcancel : (1 / zN) * (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b) =
        (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (1 / e) := by
      rw [hsqrt_b]
      field_simp [hzN_pos.ne', he_pos.ne', (Real.sqrt_pos.2 ha_pos).ne']
    calc (1 / zN) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (-(b * Real.sin θ ^ 2))
        ≤ (1 / zN) * (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt b) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (1 / e) := hcancel
      _ ≤ (2 * Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) * (Real.sqrt 2 / R) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * Real.sqrt 2 * (Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by ring
      _ ≤ 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a) / R := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]

lemma normSq6_rayVec_le {F κ_max a₁ a₂ b ξ e₁ e₂ θ : ℝ}
    (hF : 0 < F) (hκmax : 0 < κ_max)
    (hκ : 0 ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) :
    normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) ≤
      (4 + 8 * (κ_max / F) ^ 2 + 6) *
        (1 + ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 4) := by
  set t : ℝ := (e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖
  set κ : ℝ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have hzF : F ≤ ‖zParam F ξ‖ := le_norm_zParam hF ξ
  have hz_pos : 0 < ‖zParam F ξ‖ := norm_zParam_pos hF ξ
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hqdiv : ‖(((e₁ * Real.cos θ + e₂ * Real.sin θ : ℝ) : ℂ)) / zParam F ξ‖ = |t| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz_pos]
  have h0 : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ 0‖ ^ 2 ≤ 2 * t ^ 4 + 8 * (κ_max / F) ^ 2 := by
    have htri : ‖-(((((e₁ * Real.cos θ + e₂ * Real.sin θ : ℝ) : ℂ)) / zParam F ξ) ^ 2) +
        2 * (κ : ℂ) / zParam F ξ‖ ≤ t ^ 2 + 2 * κ_max / F := by
      calc _ ≤ ‖-(((((e₁ * Real.cos θ + e₂ * Real.sin θ : ℝ) : ℂ)) / zParam F ξ) ^ 2)‖ +
              ‖2 * (κ : ℂ) / zParam F ξ‖ := norm_add_le _ _
        _ = t ^ 2 + 2 * κ / ‖zParam F ξ‖ := by
            rw [norm_neg, norm_pow, hqdiv, sq_abs, norm_div, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg hκ.1]
        _ ≤ t ^ 2 + 2 * κ_max / F := by
            have hdiv : κ / ‖zParam F ξ‖ ≤ κ_max / F :=
              div_le_div₀ hκmax.le hκ.2 hF hzF
            rw [mul_div_assoc, mul_div_assoc]; linarith
    have hsq : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ 0‖ ^ 2 ≤ (t ^ 2 + 2 * κ_max / F) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (2 * κ_max / F) ^ 2 = 4 * (κ_max / F) ^ 2 := by ring
    nlinarith [sq_nonneg (t ^ 2 - 2 * κ_max / F)]
  have h1 : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ 1‖ ^ 2 ≤ 1 := by
    unfold rayVec; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
    nlinarith [sq_nonneg (Real.cos θ)]
  have h2 : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ 2‖ ^ 2 ≤ 1 := by
    unfold rayVec; dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hs2' : Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
    nlinarith [sq_nonneg (Real.sin θ)]
  have h3 : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ 3‖ ^ 2 ≤ 2 * t ^ 2 := by
    unfold rayVec; dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, norm_mul, Complex.norm_I, one_mul,
      hqdiv, mul_pow, mul_pow, hs2, sq_abs, sq_abs]
    have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
    nlinarith [sq_nonneg t]
  have h4 : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ 4‖ ^ 2 ≤ 2 * t ^ 2 := by
    unfold rayVec; dsimp only
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, norm_mul, Complex.norm_I, one_mul,
      hqdiv, mul_pow, mul_pow, hs2, sq_abs, sq_abs]
    have hs2' : Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
    nlinarith [sq_nonneg t]
  have h5 : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ 5‖ ^ 2 ≤ 2 := by
    unfold rayVec; dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Complex.norm_real, Real.norm_eq_abs, mul_pow, hs2, sq_abs, mul_pow]
    have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
    have hs2' : Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
    nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have ht2 : t ^ 2 ≤ 1 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1)]
  unfold normSq6
  nlinarith [sq_nonneg (κ_max / F), sq_nonneg (t ^ 2)]

/-- **Order `-1` Upper Operator Bound for `scatNormalOpSym` (`a_N(ζ)`)**:
`‖a_N(ζ) u‖² ≤ (C / ⟨ζ⟩)² ‖u‖²` uniformly across all `(ξ, e₁, e₂) ∈ ℝ³` and all anisotropic
strictly convex bends `κ_min ≤ κ(ω) ≤ κ_max`. -/
theorem scatNormalOpSym_upper_bound
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        normSq6 (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u) ≤
          (C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  set a : ℝ := F / (4 * κ_max)
  have ha_pos : 0 < a := by positivity
  set w_max : ℝ := (Real.pi / κ_min) * Real.exp (F * S ^ 2 / (2 * κ_min)) *
      (∫ lam in (-S)..S, χ lam ^ 2) + 1
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hwmax_pos : 0 < w_max := by positivity
  set C_v : ℝ := 4 + 8 * (κ_max / F) ^ 2 + 6
  set C_poly : ℝ := C_v * (1 + (2 / a) ^ 2)
  set C_int : ℝ := 2 * Real.sqrt 2 * (Real.pi + Real.pi ^ (3 / 2 : ℝ) / Real.sqrt a)
  set C : ℝ := Real.sqrt 6 * (w_max * C_poly * C_int)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  have hw_cont := continuous_scatChiWeight_bend (F := F) (S := S) hκmin (fun θ => (hbend θ).1)
    hχ_cont
  have hcomp : ∀ i : Fin 6,
      ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u i‖ ≤
        (w_max * C_poly * C_int / R) * Real.sqrt (normSq6 u) := by
    intro i
    have hsum_eq : scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u i =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
            (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayEval F a₁ a₂ b ξ e₁ e₂ θ u := by
      unfold scatNormalOpSym scatNormalMatSym
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← integral_mul_const]
      rw [← integral_sum_fin6 fun j =>
        ((continuous_scatNormalMat_integrand hF hκmin (fun θ => (hbend θ).1) hw_cont i j
          |>.intervalIntegrable 0 (2 * Real.pi)).1.mul_const (u j))]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      unfold rayEval; simp only [Fin.sum_univ_six]; ring
    rw [hsum_eq]
    have hpt : ∀ θ : ℝ,
        ‖((scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
            (1 / ‖zParam F ξ‖) *
            Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
            starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ≤
          w_max * C_poly * Real.sqrt (normSq6 u) * (1 / ‖zParam F ξ‖) *
            Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2) := by
      intro θ
      set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
      set t := (e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖
      have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
      have hw_bd := scatChiWeight_bounds hF hκmin hS (hbend θ).1 (hbend θ).2 hχ_cont
      have hw_nn : 0 ≤ scatChiWeight F S χ κ := le_trans (by positivity) hw_bd.1
      have hw_le : scatChiWeight F S χ κ ≤ w_max := by linarith [hw_bd.2]
      have hvi_le : ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ ≤
          Real.sqrt (normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ)) :=
        Real.le_sqrt_of_sq_le (norm_sq_apply_le_normSq6 _ i)
      have hray_le : ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ≤
          Real.sqrt (normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ)) * Real.sqrt (normSq6 u) := by
        have hre : rayEval F a₁ a₂ b ξ e₁ e₂ θ u =
            inner6 (fun k => starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ k)) u := by
          unfold rayEval inner6
          simp only [Fin.sum_univ_six, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hn : normSq6 (fun k => starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ k)) =
            normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) := by
          unfold normSq6; simp only [Complex.norm_conj]
        rw [hre, ← hn]
        exact norm_inner6_le _ u
      have hprod_v : ‖starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i)‖ *
          ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖ ≤
          normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) * Real.sqrt (normSq6 u) := by
        rw [Complex.norm_conj]
        calc ‖rayVec F a₁ a₂ b ξ e₁ e₂ θ i‖ * ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖
            ≤ Real.sqrt (normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ)) *
                (Real.sqrt (normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ)) * Real.sqrt (normSq6 u)) :=
              mul_le_mul hvi_le hray_le (norm_nonneg _) (Real.sqrt_nonneg _)
          _ = normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) * Real.sqrt (normSq6 u) := by
              rw [← mul_assoc, Real.mul_self_sqrt (normSq6_nonneg _)]
      have hexp_split :
          Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
              (2 * κ * ‖zParam F ξ‖ ^ 2)) ≤
            Real.exp (-a * t ^ 2) * Real.exp (-a * t ^ 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have heq1 : -(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
            (2 * κ * ‖zParam F ξ‖ ^ 2) = -(F / (2 * κ)) * t ^ 2 := by
          dsimp only [t]; field_simp [(norm_zParam_pos hF ξ).ne', hκp.ne']
        rw [heq1]
        have hka : 2 * a ≤ F / (2 * κ) := by
          dsimp only [a]
          have h1 : F / (2 * κ_max) ≤ F / (2 * κ) :=
            div_le_div_of_nonneg_left hF.le (by positivity) (by linarith [(hbend θ).2])
          have h2 : 2 * (F / (4 * κ_max)) = F / (2 * κ_max) := by ring
          linarith
        nlinarith [sq_nonneg t]
      have hpoly : normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) * Real.exp (-a * t ^ 2) ≤ C_poly := by
        have hv_bd := normSq6_rayVec_le hF hκmax (a₁ := a₁) (a₂ := a₂) (b := b)
          (ξ := ξ) (e₁ := e₁) (e₂ := e₂) (θ := θ) ⟨hκp.le, (hbend θ).2⟩
        have ht4 : (t ^ 2) ^ 2 ≤ (2 / a) ^ 2 * Real.exp (a * t ^ 2) := by
          simpa using pow_le_exp_mul 2 ha_pos (sq_nonneg t)
        have h1t4 : (1 + t ^ 4) * Real.exp (-a * t ^ 2) ≤ 1 + (2 / a) ^ 2 := by
          have h1e : Real.exp (-a * t ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
          have h2e : t ^ 4 * Real.exp (-a * t ^ 2) ≤ (2 / a) ^ 2 := by
            have hinv : Real.exp (a * t ^ 2) * Real.exp (-a * t ^ 2) = 1 := by
              rw [← Real.exp_add]; simp
            calc t ^ 4 * Real.exp (-a * t ^ 2)
                = (t ^ 2) ^ 2 * Real.exp (-a * t ^ 2) := by ring
              _ ≤ ((2 / a) ^ 2 * Real.exp (a * t ^ 2)) * Real.exp (-a * t ^ 2) :=
                  mul_le_mul_of_nonneg_right ht4 (Real.exp_pos _).le
              _ = (2 / a) ^ 2 := by rw [mul_assoc, hinv, mul_one]
          linarith
        calc normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) * Real.exp (-a * t ^ 2)
            ≤ (C_v * (1 + t ^ 4)) * Real.exp (-a * t ^ 2) :=
              mul_le_mul_of_nonneg_right hv_bd (Real.exp_pos _).le
          _ = C_v * ((1 + t ^ 4) * Real.exp (-a * t ^ 2)) := by ring
          _ ≤ C_v * (1 + (2 / a) ^ 2) := mul_le_mul_of_nonneg_left h1t4 (by positivity)
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ scatChiWeight F S χ κ * (1 / ‖zParam F ξ‖) *
          Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
            (2 * κ * ‖zParam F ξ‖ ^ 2)))]
      calc scatChiWeight F S χ κ * (1 / ‖zParam F ξ‖) *
              Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
                (2 * κ * ‖zParam F ξ‖ ^ 2)) *
              ‖starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i)‖ *
              ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖
          = scatChiWeight F S χ κ * (1 / ‖zParam F ξ‖) *
              Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
                (2 * κ * ‖zParam F ξ‖ ^ 2)) *
              (‖starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i)‖ *
                ‖rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖) := by ring
        _ ≤ w_max * (1 / ‖zParam F ξ‖) * (Real.exp (-a * t ^ 2) * Real.exp (-a * t ^ 2)) *
              (normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) * Real.sqrt (normSq6 u)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hw_le (by positivity))
              hexp_split (Real.exp_pos _).le (by positivity))
              hprod_v (by positivity) (by positivity)
        _ = w_max * (normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) * Real.exp (-a * t ^ 2)) *
              Real.sqrt (normSq6 u) * (1 / ‖zParam F ξ‖) * Real.exp (-a * t ^ 2) := by ring
        _ ≤ w_max * C_poly * Real.sqrt (normSq6 u) * (1 / ‖zParam F ξ‖) *
              Real.exp (-a * t ^ 2) := by
            have h1 : w_max * (normSq6 (rayVec F a₁ a₂ b ξ e₁ e₂ θ) * Real.exp (-a * t ^ 2)) ≤
                w_max * C_poly := mul_le_mul_of_nonneg_left hpoly hwmax_pos.le
            have h2 := mul_le_mul_of_nonneg_right h1
              (show 0 ≤ Real.sqrt (normSq6 u) * (1 / ‖zParam F ξ‖) * Real.exp (-a * t ^ 2) by
                positivity)
            linarith
    have hint_rhs : IntervalIntegrable (fun θ : ℝ =>
        w_max * C_poly * Real.sqrt (normSq6 u) * (1 / ‖zParam F ξ‖) *
          Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ =>
        w_max * C_poly * Real.sqrt (normSq6 u) * (1 / ‖zParam F ξ‖) *
          Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2)
        ).intervalIntegrable _ _
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((scatChiWeight F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) *
              (1 / ‖zParam F ξ‖) *
              Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
                (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) *
              starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayEval F a₁ a₂ b ξ e₁ e₂ θ u‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            w_max * C_poly * Real.sqrt (normSq6 u) * (1 / ‖zParam F ξ‖) *
              Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2) :=
          intervalIntegral.norm_integral_le_of_norm_le (by positivity)
            (.of_forall fun θ _ => hpt θ) hint_rhs
      _ = w_max * C_poly * Real.sqrt (normSq6 u) *
            ((1 / ‖zParam F ξ‖) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.exp (-a * ((e₁ * Real.cos θ + e₂ * Real.sin θ) / ‖zParam F ξ‖) ^ 2)) := by
          simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      _ ≤ w_max * C_poly * Real.sqrt (normSq6 u) * (C_int / R) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_linear_sq_le hF hκmax) (by positivity)
      _ = (w_max * C_poly * C_int / R) * Real.sqrt (normSq6 u) := by ring
  have hsq : ∀ i : Fin 6,
      ‖scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u i‖ ^ 2 ≤
        (w_max * C_poly * C_int / R) ^ 2 * normSq6 u := fun i => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
    rw [mul_pow, Real.sq_sqrt (normSq6_nonneg u)] at h1
    exact h1
  have h6 : (C / R) ^ 2 = 6 * (w_max * C_poly * C_int / R) ^ 2 := by
    dsimp only [C]
    rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  rw [h6, mul_assoc]
  conv_lhs => unfold normSq6
  linarith [hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5]

/-- **Order `-1` Upper Operator Bound for `scatGaugeOpSym` (`a_G(ζ)`)**:
`‖a_G(ζ) u‖² ≤ (C / ⟨ζ⟩)² ‖u‖²` uniformly across all `(ξ, e₁, e₂) ∈ ℝ³` and all anisotropic
strictly convex bends `κ_min ≤ κ(ω) ≤ κ_max`. -/
theorem scatGaugeOpSym_upper_bound
    {F κ_max : ℝ} (hF : 0 < F) (hκmax : 0 < κ_max) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, 0 ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        normSq6 (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u) ≤
          (C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u := by
  set M : ℝ := 1 + 4 * κ_max / F
  have hM_pos : 0 < M := by positivity
  set C : ℝ := 36 * M ^ 2
  refine ⟨C, by positivity, fun a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  obtain ⟨ha1, ha2, hb⟩ := bend_coeff_bounds_local hbend
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hR_sq : R ^ 2 = ‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2 := by
    dsimp only [R]; rw [Real.sq_sqrt (by positivity), norm_sq_zParam]
  have hR_eq : Real.sqrt (‖zParam F ξ‖ ^ 2 + e₁ ^ 2 + e₂ ^ 2) = R := by
    rw [← hR_sq, Real.sqrt_sq hR_pos.le]
  have hz_le : ‖zParam F ξ‖ ≤ R := by
    have : ‖zParam F ξ‖ ^ 2 ≤ R ^ 2 := by rw [hR_sq]; nlinarith [sq_nonneg e₁, sq_nonneg e₂]
    nlinarith [norm_nonneg (zParam F ξ)]
  have he1_le : |e₁| ≤ R := by
    have : e₁ ^ 2 ≤ R ^ 2 := by
      rw [hR_sq]; nlinarith [sq_nonneg ‖zParam F ξ‖, sq_nonneg e₂]
    nlinarith [abs_nonneg e₁, sq_abs e₁]
  have he2_le : |e₂| ≤ R := by
    have : e₂ ^ 2 ≤ R ^ 2 := by
      rw [hR_sq]; nlinarith [sq_nonneg ‖zParam F ξ‖, sq_nonneg e₁]
    nlinarith [abs_nonneg e₂, sq_abs e₂]
  have hF_le : F ≤ R := (le_norm_zParam hF ξ).trans hz_le
  have hk_le : 4 * κ_max ≤ M * R := by
    have h1 : 4 * κ_max = (4 * κ_max / F) * F := by field_simp [hF.ne']
    rw [h1]
    have h2 : (4 * κ_max / F) * F ≤ (4 * κ_max / F) * R :=
      mul_le_mul_of_nonneg_left hF_le (by positivity)
    dsimp only [M]; nlinarith [hR_pos]
  have hMR : R ≤ M * R := by
    have hM1 : 1 ≤ M := by
      dsimp only [M]; linarith [show 0 ≤ 4 * κ_max / F by positivity]
    nlinarith [hR_pos]
  have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    rwa [Real.sqrt_one] at h
  have hs2_le : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hinv_s2 : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]; exact hs2_ge
  have hdiv_bd : normSq3 (divScatCurved F a₁ a₂ b ξ e₁ e₂ u) ≤
      18 * (M * R) ^ 2 * normSq6 u := by
    have hsum6 : ∀ x₀ x₁ x₂ x₃ x₄ x₅ : ℂ,
        ‖x₀ + x₁ + x₂ + x₃ + x₄ + x₅‖ ^ 2 ≤
          6 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 + ‖x₅‖ ^ 2) := by
      intro x₀ x₁ x₂ x₃ x₄ x₅
      have h := norm_add_le (x₀ + x₁ + x₂ + x₃ + x₄) x₅
      have h1 := norm_add_le (x₀ + x₁ + x₂ + x₃) x₄
      have h2 := norm_add_le (x₀ + x₁ + x₂) x₃
      have h3 := norm_add_le (x₀ + x₁) x₂
      have h4 := norm_add_le x₀ x₁
      have hle : ‖x₀ + x₁ + x₂ + x₃ + x₄ + x₅‖ ≤
          ‖x₀‖ + ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ := by linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hcs : (‖x₀‖ + ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖) ^ 2 ≤
          6 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 + ‖x₅‖ ^ 2) := by
        have hid : 6 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 + ‖x₅‖ ^ 2) -
            (‖x₀‖ + ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖) ^ 2 =
            (‖x₀‖ - ‖x₁‖) ^ 2 + (‖x₀‖ - ‖x₂‖) ^ 2 + (‖x₀‖ - ‖x₃‖) ^ 2 +
            (‖x₀‖ - ‖x₄‖) ^ 2 + (‖x₀‖ - ‖x₅‖) ^ 2 + (‖x₁‖ - ‖x₂‖) ^ 2 +
            (‖x₁‖ - ‖x₃‖) ^ 2 + (‖x₁‖ - ‖x₄‖) ^ 2 + (‖x₁‖ - ‖x₅‖) ^ 2 +
            (‖x₂‖ - ‖x₃‖) ^ 2 + (‖x₂‖ - ‖x₄‖) ^ 2 + (‖x₂‖ - ‖x₅‖) ^ 2 +
            (‖x₃‖ - ‖x₄‖) ^ 2 + (‖x₃‖ - ‖x₅‖) ^ 2 + (‖x₄‖ - ‖x₅‖) ^ 2 := by ring
        have hpos : 0 ≤ (‖x₀‖ - ‖x₁‖) ^ 2 + (‖x₀‖ - ‖x₂‖) ^ 2 + (‖x₀‖ - ‖x₃‖) ^ 2 +
            (‖x₀‖ - ‖x₄‖) ^ 2 + (‖x₀‖ - ‖x₅‖) ^ 2 + (‖x₁‖ - ‖x₂‖) ^ 2 +
            (‖x₁‖ - ‖x₃‖) ^ 2 + (‖x₁‖ - ‖x₄‖) ^ 2 + (‖x₁‖ - ‖x₅‖) ^ 2 +
            (‖x₂‖ - ‖x₃‖) ^ 2 + (‖x₂‖ - ‖x₄‖) ^ 2 + (‖x₂‖ - ‖x₅‖) ^ 2 +
            (‖x₃‖ - ‖x₄‖) ^ 2 + (‖x₃‖ - ‖x₅‖) ^ 2 + (‖x₄‖ - ‖x₅‖) ^ 2 := by positivity
        linarith
      exact hsq.trans hcs
    have hcoeff : ∀ (c : ℂ) (x : ℂ), ‖c‖ ≤ M * R → ‖c * x‖ ^ 2 ≤ (M * R) ^ 2 * ‖x‖ ^ 2 := by
      intro c x hc
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)
    have hzb : ‖-starRingEnd ℂ (zParam F ξ)‖ ≤ M * R := by
      rw [norm_neg, Complex.norm_conj]; linarith
    have h2a1 : ‖2 * (a₁ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h2a2 : ‖2 * (a₂ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h2b : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ)‖ ≤ M * R := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs]
      nlinarith [abs_nonneg b]
    have hie1 : ‖-Complex.I * (e₁ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hie2 : ‖-Complex.I * (e₂ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hie1s : ‖-(Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ))‖ ≤ M * R := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have : |e₁| / Real.sqrt 2 ≤ |e₁| := div_le_self (abs_nonneg _) hs2_ge
      linarith
    have hie2s : ‖-(Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ))‖ ≤ M * R := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have : |e₂| / Real.sqrt 2 ≤ |e₂| := div_le_self (abs_nonneg _) hs2_ge
      linarith
    have hzbs : ‖-(starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ))‖ ≤ M * R := by
      rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have : ‖zParam F ξ‖ / Real.sqrt 2 ≤ ‖zParam F ξ‖ := div_le_self (norm_nonneg _) hs2_ge
      linarith
    have hd0 : ‖divScatCurved F a₁ a₂ b ξ e₁ e₂ u 0‖ ^ 2 ≤ 6 * (M * R) ^ 2 * normSq6 u := by
      have hrew : divScatCurved F a₁ a₂ b ξ e₁ e₂ u 0 =
          (-starRingEnd ℂ (zParam F ξ)) * u 0 + (2 * (a₁ : ℂ)) * u 1 + (2 * (a₂ : ℂ)) * u 2 +
          (-(Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ))) * u 3 +
          (-(Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ))) * u 4 +
          (2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ)) * u 5 := by
        unfold divScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum6 _ _ _ _ _ _).trans ?_
      unfold normSq6
      linarith [hcoeff _ (u 0) hzb, hcoeff _ (u 1) h2a1, hcoeff _ (u 2) h2a2,
        hcoeff _ (u 3) hie1s, hcoeff _ (u 4) hie2s, hcoeff _ (u 5) h2b]
    have hd1 : ‖divScatCurved F a₁ a₂ b ξ e₁ e₂ u 1‖ ^ 2 ≤ 6 * (M * R) ^ 2 * normSq6 u := by
      have hrew : divScatCurved F a₁ a₂ b ξ e₁ e₂ u 1 =
          0 + (-Complex.I * (e₁ : ℂ)) * u 1 + 0 +
          (-(starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ))) * u 3 + 0 +
          (-(Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ))) * u 5 := by
        unfold divScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum6 _ _ _ _ _ _).trans ?_
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      unfold normSq6
      have h1 := hcoeff _ (u 1) hie1
      have h3 := hcoeff _ (u 3) hzbs
      have h5 := hcoeff _ (u 5) hie2s
      have h0 : 0 ≤ (M * R) ^ 2 * (‖u 0‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 4‖ ^ 2) := by positivity
      linarith
    have hd2 : ‖divScatCurved F a₁ a₂ b ξ e₁ e₂ u 2‖ ^ 2 ≤ 6 * (M * R) ^ 2 * normSq6 u := by
      have hrew : divScatCurved F a₁ a₂ b ξ e₁ e₂ u 2 =
          0 + 0 + (-Complex.I * (e₂ : ℂ)) * u 2 + 0 +
          (-(starRingEnd ℂ (zParam F ξ) / ((Real.sqrt 2 : ℝ) : ℂ))) * u 4 +
          (-(Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ))) * u 5 := by
        unfold divScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum6 _ _ _ _ _ _).trans ?_
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      unfold normSq6
      have h2 := hcoeff _ (u 2) hie2
      have h4 := hcoeff _ (u 4) hzbs
      have h5 := hcoeff _ (u 5) hie1s
      have h0 : 0 ≤ (M * R) ^ 2 * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 3‖ ^ 2) := by positivity
      linarith
    unfold normSq3; linarith
  have hd_bd : ∀ v : Fin 3 → ℂ,
      normSq6 (dScatCurved F a₁ a₂ b ξ e₁ e₂ v) ≤ 18 * (M * R) ^ 2 * normSq3 v := by
    intro v
    have hsum3 : ∀ x₀ x₁ x₂ : ℂ,
        ‖x₀ + x₁ + x₂‖ ^ 2 ≤ 3 * (‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by
      intro x₀ x₁ x₂
      have hle : ‖x₀ + x₁ + x₂‖ ≤ ‖x₀‖ + ‖x₁‖ + ‖x₂‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith [hsq, sq_nonneg (‖x₀‖ - ‖x₁‖), sq_nonneg (‖x₀‖ - ‖x₂‖), sq_nonneg (‖x₁‖ - ‖x₂‖)]
    have hcoeff : ∀ (c x : ℂ), ‖c‖ ≤ M * R → ‖c * x‖ ^ 2 ≤ (M * R) ^ 2 * ‖x‖ ^ 2 := by
      intro c x hc
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2) (sq_nonneg _)
    have hz1 : ‖-zParam F ξ‖ ≤ M * R := by rw [norm_neg]; linarith
    have h2a1 : ‖2 * (a₁ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h2a2 : ‖2 * (a₂ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h2b : ‖2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ)‖ ≤ M * R := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_eq_abs]; nlinarith [abs_nonneg b]
    have hie1 : ‖Complex.I * (e₁ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hie2 : ‖Complex.I * (e₂ : ℂ)‖ ≤ M * R := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hie1s : ‖Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ≤ M * R := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have : |e₁| / Real.sqrt 2 ≤ |e₁| := div_le_self (abs_nonneg _) hs2_ge; linarith
    have hie2s : ‖Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)‖ ≤ M * R := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have : |e₂| / Real.sqrt 2 ≤ |e₂| := div_le_self (abs_nonneg _) hs2_ge; linarith
    have hzs : ‖-(zParam F ξ / ((Real.sqrt 2 : ℝ) : ℂ))‖ ≤ M * R := by
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have : ‖zParam F ξ‖ / Real.sqrt 2 ≤ ‖zParam F ξ‖ := div_le_self (norm_nonneg _) hs2_ge
      linarith
    have hc0 : ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ v 0‖ ^ 2 ≤ 3 * (M * R) ^ 2 * normSq3 v := by
      unfold dScatCurved normSq3; dsimp only
      exact (hcoeff _ (v 0) hz1).trans
        (single_le_three_sum3 (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _))
    have hc1 : ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ v 1‖ ^ 2 ≤ 3 * (M * R) ^ 2 * normSq3 v := by
      have hrew : dScatCurved F a₁ a₂ b ξ e₁ e₂ v 1 =
          (2 * (a₁ : ℂ)) * v 0 + (Complex.I * (e₁ : ℂ)) * v 1 + 0 := by
        unfold dScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum3 _ _ _).trans ?_
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      unfold normSq3
      have h0 := hcoeff _ (v 0) h2a1
      have h1 := hcoeff _ (v 1) hie1
      have h2 : 0 ≤ (M * R) ^ 2 * ‖v 2‖ ^ 2 := by positivity
      linarith
    have hc2 : ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ v 2‖ ^ 2 ≤ 3 * (M * R) ^ 2 * normSq3 v := by
      have hrew : dScatCurved F a₁ a₂ b ξ e₁ e₂ v 2 =
          (2 * (a₂ : ℂ)) * v 0 + 0 + (Complex.I * (e₂ : ℂ)) * v 2 := by
        unfold dScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum3 _ _ _).trans ?_
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      unfold normSq3
      have h0 := hcoeff _ (v 0) h2a2
      have h2 := hcoeff _ (v 2) hie2
      have h1 : 0 ≤ (M * R) ^ 2 * ‖v 1‖ ^ 2 := by positivity
      linarith
    have hc3 : ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ v 3‖ ^ 2 ≤ 3 * (M * R) ^ 2 * normSq3 v := by
      have hrew : dScatCurved F a₁ a₂ b ξ e₁ e₂ v 3 =
          (Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) * v 0 +
          (-(zParam F ξ / ((Real.sqrt 2 : ℝ) : ℂ))) * v 1 + 0 := by
        unfold dScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum3 _ _ _).trans ?_
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      unfold normSq3
      have h0 := hcoeff _ (v 0) hie1s
      have h1 := hcoeff _ (v 1) hzs
      have h2 : 0 ≤ (M * R) ^ 2 * ‖v 2‖ ^ 2 := by positivity
      linarith
    have hc4 : ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ v 4‖ ^ 2 ≤ 3 * (M * R) ^ 2 * normSq3 v := by
      have hrew : dScatCurved F a₁ a₂ b ξ e₁ e₂ v 4 =
          (Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) * v 0 + 0 +
          (-(zParam F ξ / ((Real.sqrt 2 : ℝ) : ℂ))) * v 2 := by
        unfold dScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum3 _ _ _).trans ?_
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      unfold normSq3
      have h0 := hcoeff _ (v 0) hie2s
      have h2 := hcoeff _ (v 2) hzs
      have h1 : 0 ≤ (M * R) ^ 2 * ‖v 1‖ ^ 2 := by positivity
      linarith
    have hc5 : ‖dScatCurved F a₁ a₂ b ξ e₁ e₂ v 5‖ ^ 2 ≤ 3 * (M * R) ^ 2 * normSq3 v := by
      have hrew : dScatCurved F a₁ a₂ b ξ e₁ e₂ v 5 =
          (2 * ((Real.sqrt 2 : ℝ) : ℂ) * (b : ℂ)) * v 0 +
          (Complex.I * (e₂ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) * v 1 +
          (Complex.I * (e₁ : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ)) * v 2 := by
        unfold dScatCurved; dsimp only; ring
      rw [hrew]
      refine (hsum3 _ _ _).trans ?_
      unfold normSq3
      have h0 := hcoeff _ (v 0) h2b
      have h1 := hcoeff _ (v 1) hie2s
      have h2 := hcoeff _ (v 2) hie1s
      linarith
    unfold normSq6; linarith
  have hscale : normSq6 (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u) =
      (1 / R ^ 3) ^ 2 *
        normSq6 (dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u)) := by
    unfold normSq6 scatGaugeOpSym
    simp only [hR_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / R ^ 3), mul_pow]
    ring
  rw [hscale]
  calc (1 / R ^ 3) ^ 2 *
          normSq6 (dScatCurved F a₁ a₂ b ξ e₁ e₂ (divScatCurved F a₁ a₂ b ξ e₁ e₂ u))
      ≤ (1 / R ^ 3) ^ 2 * (18 * (M * R) ^ 2 * (18 * (M * R) ^ 2 * normSq6 u)) :=
        mul_le_mul_of_nonneg_left
          ((hd_bd _).trans (mul_le_mul_of_nonneg_left hdiv_bd (by positivity))) (by positivity)
    _ = (18 * M ^ 2 / R) ^ 2 * normSq6 u := by
        field_simp [hR_pos.ne']
    _ ≤ (C / R) ^ 2 * normSq6 u := by
        refine mul_le_mul_of_nonneg_right ?_ (normSq6_nonneg u)
        have h18 : 18 * M ^ 2 ≤ C := by dsimp only [C]; linarith [sq_nonneg M]
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h18 hR_pos.le) 2

/-- **Order `-1` Upper Operator Bound for the Full Symbol Operator `a_F(ζ) = a_N(ζ) + a_G(ζ)`**:
`‖a_F(ζ) u‖² ≤ (C / ⟨ζ⟩)² ‖u‖²` uniformly across all `(ξ, e₁, e₂) ∈ ℝ³` and all anisotropic
strictly convex bends `κ_min ≤ κ(ω) ≤ κ_max`. -/
theorem scatFullOpSym_upper_bound
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b ξ e₁ e₂ : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → ℂ,
        normSq6 (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u) ≤
          (C / Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) ^ 2 * normSq6 u := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  obtain ⟨C₁, hC₁, hN⟩ := scatNormalOpSym_upper_bound hF hκmin hκle hS hχ_cont
  obtain ⟨C₂, hC₂, hG⟩ := scatGaugeOpSym_upper_bound hF hκmax
  refine ⟨Real.sqrt (2 * (C₁ ^ 2 + C₂ ^ 2)), Real.sqrt_pos.2 (by positivity),
    fun a₁ a₂ b ξ e₁ e₂ hbend u => ?_⟩
  set R : ℝ := Real.sqrt (F ^ 2 + ξ ^ 2 + e₁ ^ 2 + e₂ ^ 2)
  have h1 := hN a₁ a₂ b ξ e₁ e₂ hbend u
  have h2 := hG a₁ a₂ b ξ e₁ e₂ (fun θ => ⟨le_trans hκmin.le (hbend θ).1, (hbend θ).2⟩) u
  calc normSq6 (scatFullOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u)
      ≤ 2 * (normSq6 (scatNormalOpSym F a₁ a₂ b ξ e₁ e₂ (scatChiWeight F S χ) u) +
          normSq6 (scatGaugeOpSym F a₁ a₂ b ξ e₁ e₂ u)) := normSq6_add_le _ _
    _ ≤ 2 * ((C₁ / R) ^ 2 * normSq6 u + (C₂ / R) ^ 2 * normSq6 u) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = (Real.sqrt (2 * (C₁ ^ 2 + C₂ ^ 2)) / R) ^ 2 * normSq6 u := by
        rw [div_pow, div_pow, div_pow,
          Real.sq_sqrt (show 0 ≤ 2 * (C₁ ^ 2 + C₂ ^ 2) by positivity)]
        ring

/-! ## Section 2: Exact Closed-Form Physical-Space Kernel `K_{ij}(Δ)` & Decay -/

/-- Exact `λ`-moment factor `M_χ(κ) = ∫_{-S}^S χ(λ)² exp(F λ² / (2 κ)) dλ`, satisfying
`scatChiWeight F S χ κ = (π / κ) * chiMoment F S χ κ`. -/
noncomputable def chiMoment (F S : ℝ) (χ : ℝ → ℝ) (κ : ℝ) : ℝ :=
  ∫ lam in (-S)..S, χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))

lemma scatChiWeight_eq_chiMoment (F S : ℝ) (χ : ℝ → ℝ) (κ : ℝ) :
    scatChiWeight F S χ κ = (Real.pi / κ) * chiMoment F S χ κ := rfl

lemma chiMoment_bounds {F κ_min κ_max S κ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S) (hκlo : κ_min ≤ κ) (_hκhi : κ ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    0 ≤ chiMoment F S χ κ ∧
      chiMoment F S χ κ ≤
        Real.exp (F * S ^ 2 / (2 * κ_min)) * ∫ lam in (-S)..S, χ lam ^ 2 := by
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have hSle : -S ≤ S := by linarith
  have hi_base : IntervalIntegrable (fun lam : ℝ => χ lam ^ 2) volume (-S) S :=
    (hχ_cont.pow 2).intervalIntegrable _ _
  have hi_wt : IntervalIntegrable
      (fun lam : ℝ => χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))) volume (-S) S :=
    ((hχ_cont.pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.pow 2)).div_const _))).intervalIntegrable _ _
  constructor
  · exact intervalIntegral.integral_nonneg hSle fun _ _ => by positivity
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hSle hi_wt (hi_base.const_mul _) fun lam hlam => ?_
    have hlam2 : lam ^ 2 ≤ S ^ 2 := by nlinarith [hlam.1, hlam.2]
    have hfrac : F * lam ^ 2 / (2 * κ) ≤ F * S ^ 2 / (2 * κ_min) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by linarith)
    nlinarith [Real.exp_le_exp.2 hfrac, sq_nonneg (χ lam)]

lemma hasDerivAt_chiMoment {F S κ : ℝ} (hF : 0 < F) (hS : 0 < S) (hκ : 0 < κ)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    HasDerivAt (chiMoment F S χ)
      (∫ lam in (-S)..S,
        χ lam ^ 2 * (-(F * lam ^ 2 / (2 * κ ^ 2))) * Real.exp (F * lam ^ 2 / (2 * κ))) κ := by
  set δ : ℝ := κ / 2
  have hδ : 0 < δ := by positivity
  have hs : Set.Ioi δ ∈ 𝓝 κ := Ioi_mem_nhds (by dsimp only [δ]; linarith)
  have hF_meas : ∀ᶠ x in 𝓝 κ, AEStronglyMeasurable
      (fun lam : ℝ => χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * x)))
      (volume.restrict (uIoc (-S) S)) := by
    filter_upwards [hs] with x hx
    exact (((hχ_cont.pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.pow 2)).div_const _))).aestronglyMeasurable)
  have hF_int : IntervalIntegrable
      (fun lam : ℝ => χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))) volume (-S) S :=
    ((hχ_cont.pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.pow 2)).div_const _))).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable
      (fun lam : ℝ => χ lam ^ 2 * (-(F * lam ^ 2 / (2 * κ ^ 2))) *
        Real.exp (F * lam ^ 2 / (2 * κ))) (volume.restrict (uIoc (-S) S)) :=
    ((((hχ_cont.pow 2).mul (((continuous_const.mul (continuous_id.pow 2)).div_const _).neg)).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.pow 2)).div_const _)))).aestronglyMeasurable
  set bound : ℝ → ℝ := fun lam =>
    χ lam ^ 2 * (F * S ^ 2 / (2 * δ ^ 2)) * Real.exp (F * S ^ 2 / (2 * δ))
  have hbound_int : IntervalIntegrable bound volume (-S) S :=
    (((hχ_cont.pow 2).mul continuous_const).mul continuous_const).intervalIntegrable _ _
  have h_bound : ∀ᵐ lam ∂volume, lam ∈ uIoc (-S) S → ∀ x ∈ Set.Ioi δ,
      ‖χ lam ^ 2 * (-(F * lam ^ 2 / (2 * x ^ 2))) * Real.exp (F * lam ^ 2 / (2 * x))‖ ≤
        bound lam := by
    refine .of_forall fun lam hlam x hx => ?_
    have hSle : -S ≤ S := by linarith
    rw [uIoc_of_le hSle] at hlam
    have hlam2 : lam ^ 2 ≤ S ^ 2 := by nlinarith [hlam.1, hlam.2]
    have hx_pos : 0 < x := lt_trans hδ hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg (χ lam)),
      abs_of_nonneg (by positivity : 0 ≤ F * lam ^ 2 / (2 * x ^ 2)),
      abs_of_pos (Real.exp_pos _)]
    have hf1 : F * lam ^ 2 / (2 * x ^ 2) ≤ F * S ^ 2 / (2 * δ ^ 2) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith [hx.le])
    have hf2 : Real.exp (F * lam ^ 2 / (2 * x)) ≤ Real.exp (F * S ^ 2 / (2 * δ)) :=
      Real.exp_le_exp.2 (div_le_div₀ (by positivity) (by nlinarith) (by positivity)
        (by linarith [hx.le]))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf1 (sq_nonneg _)) hf2 (Real.exp_pos _).le
      (by positivity)
  have h_diff : ∀ᵐ lam ∂volume, lam ∈ uIoc (-S) S → ∀ x ∈ Set.Ioi δ,
      HasDerivAt (fun y : ℝ => χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * y)))
        (χ lam ^ 2 * (-(F * lam ^ 2 / (2 * x ^ 2))) * Real.exp (F * lam ^ 2 / (2 * x))) x := by
    refine .of_forall fun lam _ x hx => ?_
    have hx_pos : 0 < x := lt_trans hδ hx
    have hdiv : HasDerivAt (fun y : ℝ => F * lam ^ 2 / (2 * y))
        (-(F * lam ^ 2 / (2 * x ^ 2))) x := by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 := (hasDerivAt_const x (F * lam ^ 2)).div h1 (by positivity)
      convert h2 using 1
      field_simp [hx_pos.ne']
      ring
    have hexp := hdiv.exp
    have hmul := hexp.const_mul (χ lam ^ 2)
    convert hmul using 1
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff).2

/-- Real symmetric 2-tensor rank-1 tangent vector `(v², w₁², w₂², √2 v w₁, √2 v w₂, √2 w₁ w₂)`
in orthonormal `Sym²(ℝ³)` coordinates. -/
noncomputable def kernelTensorVec (v w₁ w₂ : ℝ) : Fin 6 → ℝ :=
  let s2 := Real.sqrt 2
  fun i => match i with
    | 0 => v ^ 2
    | 1 => w₁ ^ 2
    | 2 => w₂ ^ 2
    | 3 => s2 * (v * w₁)
    | 4 => s2 * (v * w₂)
    | 5 => s2 * (w₁ * w₂)

lemma kernelTensorVec_neg (v w₁ w₂ : ℝ) (i : Fin 6) :
    kernelTensorVec (-v) (-w₁) (-w₂) i = kernelTensorVec v w₁ w₂ i := by
  fin_cases i <;> (unfold kernelTensorVec; dsimp only; ring)

lemma parabolicTensorVec_eq_kernelTensorVec (a₁ a₂ b lam θ s : ℝ) (i : Fin 6) :
    parabolicTensorVec a₁ a₂ b lam θ s i =
      ((kernelTensorVec (lam + 2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * s)
        (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) := by
  fin_cases i <;> simp [parabolicTensorVec, kernelTensorVec]

lemma abs_kernelTensorVec_le {v w₁ w₂ : ℝ} (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1) (i : Fin 6) :
    |kernelTensorVec v w₁ w₂ i| ≤ 2 * (1 + v ^ 2) := by
  have hs2 : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have hv : |v| ≤ 1 + v ^ 2 := by
    nlinarith [sq_nonneg (|v| - 1), sq_abs v]
  fin_cases i <;> unfold kernelTensorVec <;> dsimp only
  · rw [abs_of_nonneg (sq_nonneg v)]; nlinarith
  · rw [abs_of_nonneg (sq_nonneg w₁)]; nlinarith [sq_abs w₁, abs_nonneg w₁, sq_nonneg v]
  · rw [abs_of_nonneg (sq_nonneg w₂)]; nlinarith [sq_abs w₂, abs_nonneg w₂, sq_nonneg v]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have : |v| * |w₁| ≤ 1 + v ^ 2 := by nlinarith [abs_nonneg v, abs_nonneg w₁]
    nlinarith [Real.sqrt_nonneg 2]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have : |v| * |w₂| ≤ 1 + v ^ 2 := by nlinarith [abs_nonneg v, abs_nonneg w₂]
    nlinarith [Real.sqrt_nonneg 2]
  · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have : |w₁| * |w₂| ≤ 1 := by nlinarith [abs_nonneg w₁, abs_nonneg w₂]
    nlinarith [Real.sqrt_nonneg 2, sq_nonneg v]

/-- **Exact closed-form physical-space kernel `K_{ij}(Δ)`** of the frozen curved scattering normal
operator `N_frozen = B_F^* χ² B_F`, vanishing on the `Δ₁ = Δ₂ = 0` axis:
`K_{ij}(Δ) = (chiMoment F S χ κ / (κ r²)) * exp(-F (u²/(2κ) + κ r²/2))` times
`p_i(u - κ r, w) * p_j(u + κ r, w)`,
where `r = √(Δ₁² + Δ₂²)`, `w = (Δ₁/r, Δ₂/r)`, `κ = bendForm a₁ a₂ b w₁ w₂`, `u = Δ₀ / r`. -/
noncomputable def frozenNormalKernel (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (Δ : E3) : ℝ :=
  let rsq : ℝ := Δ 1 ^ 2 + Δ 2 ^ 2
  if rsq = 0 then 0
  else
    let r : ℝ := Real.sqrt rsq
    let w₁ : ℝ := Δ 1 / r
    let w₂ : ℝ := Δ 2 / r
    let κ : ℝ := bendForm a₁ a₂ b w₁ w₂
    let u : ℝ := Δ 0 / r
    (chiMoment F S χ κ / (κ * rsq)) *
      Real.exp (-F * (u ^ 2 / (2 * κ) + κ * rsq / 2)) *
      kernelTensorVec (u - κ * r) w₁ w₂ i *
      kernelTensorVec (u + κ * r) w₁ w₂ j

/-- **Exact adjoint reflection symmetry**: `K_{ij}(-Δ) = K_{ji}(Δ)` for every `Δ ∈ ℝ³`. -/
theorem frozenNormalKernel_neg (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (Δ : E3) :
    frozenNormalKernel F a₁ a₂ b S χ i j (-Δ) = frozenNormalKernel F a₁ a₂ b S χ j i Δ := by
  unfold frozenNormalKernel
  have h0 : (-Δ) 0 = -(Δ 0) := rfl
  have h1 : (-Δ) 1 = -(Δ 1) := rfl
  have h2 : (-Δ) 2 = -(Δ 2) := rfl
  simp only [h0, h1, h2, neg_sq]
  split_ifs with hr
  · rfl
  · set r : ℝ := Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)
    simp only [neg_div]
    have hκ : bendForm a₁ a₂ b (-(Δ 1 / r)) (-(Δ 2 / r)) =
        bendForm a₁ a₂ b (Δ 1 / r) (Δ 2 / r) := by
      unfold bendForm; ring
    have hu : (-(Δ 0 / r)) ^ 2 = (Δ 0 / r) ^ 2 := neg_sq _
    rw [hκ, hu,
      show -(Δ 0 / r) - bendForm a₁ a₂ b (Δ 1 / r) (Δ 2 / r) * r =
        -(Δ 0 / r + bendForm a₁ a₂ b (Δ 1 / r) (Δ 2 / r) * r) by ring,
      show -(Δ 0 / r) + bendForm a₁ a₂ b (Δ 1 / r) (Δ 2 / r) * r =
        -(Δ 0 / r - bendForm a₁ a₂ b (Δ 1 / r) (Δ 2 / r) * r) by ring,
      kernelTensorVec_neg, kernelTensorVec_neg]
    ring

private lemma bendForm_unit_bounds {a₁ a₂ b κ_min κ_max w₁ w₂ : ℝ}
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    (hw : w₁ ^ 2 + w₂ ^ 2 = 1) :
    κ_min ≤ bendForm a₁ a₂ b w₁ w₂ ∧ bendForm a₁ a₂ b w₁ w₂ ≤ κ_max := by
  set ζ : ℂ := ⟨w₁, w₂⟩
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ]
    rw [show w₁ * w₁ + w₂ * w₂ = 1 by linarith, Real.sqrt_one]
  set θ : ℝ := Complex.arg ζ
  have hc : Real.cos θ = w₁ := by
    have hζ_ne : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ_norm; norm_num at hζ_norm
    have := Complex.cos_arg hζ_ne
    rw [hζ_norm, div_one] at this; exact this
  have hs : Real.sin θ = w₂ := by
    have := Complex.sin_arg ζ
    rw [hζ_norm, div_one] at this; exact this
  rw [← hc, ← hs]
  exact hbend θ

private lemma norm_sq_E3 (Δ : E3) : ‖Δ‖ ^ 2 = Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma exp_decay_split {F κ_min κ u r d₀ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hκlo : κ_min ≤ κ) (hr : 0 < r) (hd : d₀ = u * r) :
    Real.exp (-(F / 2) * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ≤
      Real.exp (F / (8 * κ_min)) * Real.exp (-(F / 4) * Real.sqrt (d₀ ^ 2 + r ^ 2)) := by
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have h1 : |d₀| / 4 ≤ u ^ 2 / (8 * κ) + κ * r ^ 2 / 8 := by
    have hsq : 0 ≤ (|u| - κ * r) ^ 2 / (8 * κ) := by positivity
    have heq : (|u| - κ * r) ^ 2 / (8 * κ) = u ^ 2 / (8 * κ) + κ * r ^ 2 / 8 - |u| * r / 4 := by
      have : |u| ^ 2 = u ^ 2 := sq_abs u
      field_simp [hκp.ne']; nlinarith
    have hd_abs : |d₀| = |u| * r := by rw [hd, abs_mul, abs_of_pos hr]
    linarith
  have h2 : r / 4 - 1 / (8 * κ_min) ≤ κ * r ^ 2 / 8 := by
    have hsq : 0 ≤ κ_min * (r - 1 / κ_min) ^ 2 / 8 := by positivity
    have heq : κ_min * (r - 1 / κ_min) ^ 2 / 8 = κ_min * r ^ 2 / 8 - r / 4 + 1 / (8 * κ_min) := by
      field_simp [hκmin.ne']; ring
    have hmono : κ_min * r ^ 2 / 8 ≤ κ * r ^ 2 / 8 := by nlinarith [sq_nonneg r]
    linarith
  have hnorm_le : Real.sqrt (d₀ ^ 2 + r ^ 2) ≤ |d₀| + r := by
    have hsq : d₀ ^ 2 + r ^ 2 ≤ (|d₀| + r) ^ 2 := by
      rw [add_sq, sq_abs]; nlinarith [abs_nonneg d₀, hr]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
  have hE : Real.sqrt (d₀ ^ 2 + r ^ 2) / 4 - 1 / (8 * κ_min) ≤
      (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) / 2 := by
    have hsub : u ^ 2 / (8 * κ) + κ * r ^ 2 / 8 + κ * r ^ 2 / 8 ≤
        (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) / 2 := by
      have hid : (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) / 2 -
          (u ^ 2 / (8 * κ) + κ * r ^ 2 / 8 + κ * r ^ 2 / 8) = u ^ 2 / (8 * κ) := by ring
      have hnn : 0 ≤ u ^ 2 / (8 * κ) := by positivity
      linarith
    linarith
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hFmul := mul_le_mul_of_nonneg_left hE hF.le
  have h1 : F * (Real.sqrt (d₀ ^ 2 + r ^ 2) / 4 - 1 / (8 * κ_min)) =
      (F / 4) * Real.sqrt (d₀ ^ 2 + r ^ 2) - F / (8 * κ_min) := by ring
  have h2 : F * ((u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) / 2) =
      (F / 2) * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) := by ring
  linarith

/-- **Uniform exponential-singular kernel decay**: for all `Δ ≠ 0` and all strictly convex
anisotropic bends `κ_min ≤ κ(ω) ≤ κ_max`,
`|K_{ij}(Δ)| ≤ C * exp(-(F / 4) * ‖Δ‖) / ‖Δ‖²`. -/
theorem abs_frozenNormalKernel_le
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ (i j : Fin 6) (Δ : E3), Δ ≠ 0 →
        |frozenNormalKernel F a₁ a₂ b S χ i j Δ| ≤
          C * Real.exp (-(F / 4) * ‖Δ‖) / ‖Δ‖ ^ 2 := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  set M_χ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1
  have hMχ_pos : 0 < M_χ := by positivity
  set K_E : ℝ := 1 + 2 * κ_max
  set aE : ℝ := F / 2
  have haE_pos : 0 < aE := by positivity
  set P_bd : ℝ := 256 * K_E ^ 3 * (1 + (3 / aE) ^ 3)
  set C : ℝ := (M_χ / κ_min) * P_bd * Real.exp (F / (8 * κ_min))
  refine ⟨C, by positivity, fun a₁ a₂ b hbend i j Δ hΔ => ?_⟩
  unfold frozenNormalKernel
  dsimp only
  set rsq : ℝ := Δ 1 ^ 2 + Δ 2 ^ 2
  split_ifs with hrsq
  · rw [abs_zero]; positivity
  · have hrsq_pos : 0 < rsq := lt_of_le_of_ne (by positivity) (Ne.symm hrsq)
    set r : ℝ := Real.sqrt rsq
    have hr_pos : 0 < r := Real.sqrt_pos.2 hrsq_pos
    have hr_sq : r ^ 2 = rsq := Real.sq_sqrt hrsq_pos.le
    set w₁ : ℝ := Δ 1 / r
    set w₂ : ℝ := Δ 2 / r
    have hw_sq : w₁ ^ 2 + w₂ ^ 2 = 1 := by
      dsimp only [w₁, w₂]; rw [div_pow, div_pow, ← add_div, hr_sq]; exact div_self hrsq
    have hw1 : |w₁| ≤ 1 := by
      have : w₁ ^ 2 ≤ 1 := by linarith [sq_nonneg w₂]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hw2 : |w₂| ≤ 1 := by
      have : w₂ ^ 2 ≤ 1 := by linarith [sq_nonneg w₁]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    set κ : ℝ := bendForm a₁ a₂ b w₁ w₂
    have hκ := bendForm_unit_bounds hbend hw_sq
    have hκp : 0 < κ := lt_of_lt_of_le hκmin hκ.1
    set u : ℝ := Δ 0 / r
    set E : ℝ := u ^ 2 / (2 * κ) + κ * rsq / 2
    have hE_nn : 0 ≤ E := by positivity
    have hnorm_eq : ‖Δ‖ ^ 2 = rsq * (1 + u ^ 2) := by
      rw [norm_sq_E3]; dsimp only [rsq, u]
      have : Δ 0 ^ 2 = rsq * (Δ 0 / r) ^ 2 := by
        rw [div_pow, hr_sq]; field_simp [hrsq]
      linarith
    have hnorm_pos : 0 < ‖Δ‖ := norm_pos_iff.2 hΔ
    have hinv_rsq : 1 / rsq = (1 + u ^ 2) / ‖Δ‖ ^ 2 := by
      rw [hnorm_eq]; field_simp [hrsq, (show (0 : ℝ) < 1 + u ^ 2 by positivity).ne']
    have hu2_le : u ^ 2 ≤ 2 * κ_max * E := by
      have h1 : u ^ 2 / (2 * κ_max) ≤ u ^ 2 / (2 * κ) :=
        div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith [hκ.2])
      have h2 : u ^ 2 / (2 * κ_max) ≤ E := by
        dsimp only [E]; linarith [show 0 ≤ κ * rsq / 2 by positivity]
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * κ_max)).1 h2
      linarith
    have hkr2_le : (κ * r) ^ 2 ≤ 2 * κ_max * E := by
      have h1 : (κ * r) ^ 2 = 2 * κ * (κ * rsq / 2) := by rw [mul_pow, hr_sq]; ring
      have h2 : κ * rsq / 2 ≤ E := by
        dsimp only [E]; linarith [show 0 ≤ u ^ 2 / (2 * κ) by positivity]
      nlinarith [hκ.2, hκp]
    have hchi := chiMoment_bounds hF hκmin hS hκ.1 hκ.2 hχ_cont
    have hchi_abs : |chiMoment F S χ κ| ≤ M_χ := by
      rw [abs_of_nonneg hchi.1]; linarith [hchi.2]
    have hvec1 := abs_kernelTensorVec_le (v := u - κ * r) hw1 hw2 i
    have hvec2 := abs_kernelTensorVec_le (v := u + κ * r) hw1 hw2 j
    have hpoly_le : (1 + u ^ 2) * (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)) ≤
        256 * K_E ^ 3 * (1 + E ^ 3) :=
      kernel_E_poly_le hκmax hE_nn hu2_le hkr2_le
    have hE3 : (1 + E ^ 3) * Real.exp (-aE * E) ≤ 1 + (3 / aE) ^ 3 := by
      have h1e : Real.exp (-aE * E) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h3 := pow_le_exp_mul 3 haE_pos hE_nn
      have hinv : Real.exp (aE * E) * Real.exp (-aE * E) = 1 := by
        rw [← Real.exp_add]; simp
      have h2e : E ^ 3 * Real.exp (-aE * E) ≤ (3 / aE) ^ 3 := by
        calc E ^ 3 * Real.exp (-aE * E)
            ≤ ((3 / aE) ^ 3 * Real.exp (aE * E)) * Real.exp (-aE * E) :=
              mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = (3 / aE) ^ 3 := by rw [mul_assoc, hinv, mul_one]
      linarith
    have hdecay : Real.exp (-aE * E) ≤
        Real.exp (F / (8 * κ_min)) * Real.exp (-(F / 4) * ‖Δ‖) := by
      have hnorm_rt : ‖Δ‖ = Real.sqrt (Δ 0 ^ 2 + r ^ 2) := by
        rw [← Real.sqrt_sq hnorm_pos.le, norm_sq_E3, hr_sq]
        dsimp only [rsq]; congr 1; ring
      rw [hnorm_rt]
      have hd0 : Δ 0 = u * r := by dsimp only [u]; field_simp [hr_pos.ne']
      simpa only [aE, E, hr_sq] using exp_decay_split hF hκmin hκ.1 hr_pos hd0
    have hexp_eq : Real.exp (-F * E) = Real.exp (-aE * E) * Real.exp (-aE * E) := by
      rw [← Real.exp_add]; congr 1; dsimp only [aE]; ring
    rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (mul_pos hκp hrsq_pos),
      abs_of_pos (Real.exp_pos _)]
    have hstep1 : |chiMoment F S χ κ| / (κ * rsq) ≤ (M_χ / κ_min) * ((1 + u ^ 2) / ‖Δ‖ ^ 2) := by
      rw [div_mul_eq_div_div, ← mul_one_div, hinv_rsq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ hMχ_pos.le hchi_abs hκmin hκ.1) (by positivity)
    calc |chiMoment F S χ κ| / (κ * rsq) * Real.exp (-F * E) *
            |kernelTensorVec (u - κ * r) w₁ w₂ i| * |kernelTensorVec (u + κ * r) w₁ w₂ j|
        ≤ ((M_χ / κ_min) * ((1 + u ^ 2) / ‖Δ‖ ^ 2)) * Real.exp (-F * E) *
            (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le)
            hvec1 (abs_nonneg _) (by positivity)) hvec2 (abs_nonneg _) (by positivity)
      _ = (M_χ / κ_min) *
            (((1 + u ^ 2) * (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2))) *
              Real.exp (-aE * E)) *
            Real.exp (-aE * E) / ‖Δ‖ ^ 2 := by
          rw [hexp_eq]; ring
      _ ≤ (M_χ / κ_min) * P_bd * (Real.exp (F / (8 * κ_min)) * Real.exp (-(F / 4) * ‖Δ‖)) /
            ‖Δ‖ ^ 2 := by
          have hp : ((1 + u ^ 2) * (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2))) *
              Real.exp (-aE * E) ≤ P_bd := by
            calc _ ≤ (256 * K_E ^ 3 * (1 + E ^ 3)) * Real.exp (-aE * E) :=
                  mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
              _ = 256 * K_E ^ 3 * ((1 + E ^ 3) * Real.exp (-aE * E)) := by ring
              _ ≤ 256 * K_E ^ 3 * (1 + (3 / aE) ^ 3) :=
                  mul_le_mul_of_nonneg_left hE3 (by positivity)
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hdecay
            (Real.exp_pos _).le (by positivity)
      _ = C * Real.exp (-(F / 4) * ‖Δ‖) / ‖Δ‖ ^ 2 := by dsimp only [C]; ring

private lemma axis_kernel_bound
    {F κ_min κ_max a₁ a₂ b S M_χ a0 : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) {Δ h : E3}
    (h1z : Δ 1 = 0) (h2z : Δ 2 = 0) (hd0_pos : 0 < |Δ 0|)
    (hMχ_eq : M_χ = Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1)
    (ha0_eq : a0 = F / (2 * κ_max))
    (hh_d0 : ‖h‖ < |Δ 0| / 2) (hh_1 : ‖h‖ < 1) (hrsq : h 1 ^ 2 + h 2 ^ 2 ≠ 0) :
    |frozenNormalKernel F a₁ a₂ b S χ i j (Δ + h)| ≤
      ((M_χ / κ_min) * (48 * (1 + κ_max ^ 4)) *
        ((2 / a0) ^ 2 + (4 / a0) ^ 4) / (|Δ 0| / 2) ^ 4) * ‖h‖ ^ 2 := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin ((hbend 0).1.trans (hbend 0).2)
  have ha0 : 0 < a0 := by rw [ha0_eq]; positivity
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hMχ_nn : 0 ≤ M_χ := by rw [hMχ_eq]; positivity
  unfold frozenNormalKernel
  have hy1 : (Δ + h) 1 = h 1 := by simp [h1z]
  have hy2 : (Δ + h) 2 = h 2 := by simp [h2z]
  have hy0 : (Δ + h) 0 = Δ 0 + h 0 := rfl
  simp only [hy0, hy1, hy2, hrsq, ↓reduceIte]
  have hrsq_pos : 0 < h 1 ^ 2 + h 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hrsq)
  set r : ℝ := Real.sqrt (h 1 ^ 2 + h 2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hrsq_pos
  have hr_sq : r ^ 2 = h 1 ^ 2 + h 2 ^ 2 := Real.sq_sqrt hrsq_pos.le
  have hr_le_h : r ≤ ‖h‖ := by
    have : r ^ 2 ≤ ‖h‖ ^ 2 := by rw [hr_sq, norm_sq_E3]; nlinarith [sq_nonneg (h 0)]
    exact le_of_sq_le_sq_nonneg (norm_nonneg h) this
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le_h hh_1
  have h0_abs_le : |h 0| ≤ ‖h‖ := by
    have : h 0 ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [norm_sq_E3]; nlinarith [sq_nonneg (h 1), sq_nonneg (h 2)]
    exact abs_le_of_sq_le_sq (norm_nonneg h) this
  have hy0_ge : |Δ 0| / 2 ≤ |Δ 0 + h 0| := by
    have := abs_sub_abs_le_abs_sub (Δ 0) (-h 0)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  set w₁ : ℝ := h 1 / r
  set w₂ : ℝ := h 2 / r
  have hw_sq : w₁ ^ 2 + w₂ ^ 2 = 1 := by
    dsimp only [w₁, w₂]; rw [div_pow, div_pow, ← add_div, hr_sq]; exact div_self hrsq
  obtain ⟨hw1, hw2⟩ := abs_le_one_of_sq_add_sq_eq_one hw_sq
  set κ : ℝ := bendForm a₁ a₂ b w₁ w₂
  have hκ := bendForm_unit_bounds hbend hw_sq
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκ.1
  set u : ℝ := (Δ 0 + h 0) / r
  have hu_abs : |u| = |Δ 0 + h 0| / r := by rw [abs_div, abs_of_pos hr_pos]
  have hu_pos : 0 < |u| := by rw [hu_abs]; exact div_pos (by linarith) hr_pos
  have hchi := chiMoment_bounds hF hκmin hS hκ.1 hκ.2 hχ_cont
  have hchi_abs : |chiMoment F S χ κ| ≤ M_χ := by
    rw [abs_of_nonneg hchi.1, hMχ_eq]; linarith [hchi.2]
  have hvec1 := abs_kernelTensorVec_le (v := u - κ * r) hw1 hw2 i
  have hvec2 := abs_kernelTensorVec_le (v := u + κ * r) hw1 hw2 j
  have hkr_le : (κ * r) ^ 4 ≤ κ_max ^ 4 := by
    have hkr1 : κ * r ≤ κ_max :=
      (mul_le_mul hκ.2 hr_lt1.le hr_pos.le hκmax.le).trans_eq (mul_one _)
    exact pow_le_pow_left₀ (mul_nonneg hκp.le hr_pos.le) hkr1 4
  have hprod_p : (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)) ≤
      48 * (1 + κ_max ^ 4) * (1 + u ^ 4) := by
    have hkp := kernel_poly_prod_le u (κ * r)
    have h4 : 1 + u ^ 4 + (κ * r) ^ 4 ≤ (1 + κ_max ^ 4) * (1 + u ^ 4) := by
      have hnn : 0 ≤ κ_max ^ 4 * u ^ 4 := by positivity
      linarith [hkr_le]
    linarith
  have hexp_le : Real.exp (-F * (u ^ 2 / (2 * κ) + κ * (h 1 ^ 2 + h 2 ^ 2) / 2)) ≤
      Real.exp (-a0 * u ^ 2) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : u ^ 2 / (2 * κ_max) ≤ u ^ 2 / (2 * κ) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith [hκ.2])
    have h2 : u ^ 2 / (2 * κ_max) ≤ u ^ 2 / (2 * κ) + κ * (h 1 ^ 2 + h 2 ^ 2) / 2 :=
      h1.trans (le_add_of_nonneg_right (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 hF.le
    have h4 : a0 * u ^ 2 = F * (u ^ 2 / (2 * κ_max)) := by rw [ha0_eq]; ring
    linarith
  have hu4_exp : (1 + u ^ 4) * Real.exp (-a0 * u ^ 2) ≤
      ((2 / a0) ^ 2 + (4 / a0) ^ 4) / u ^ 4 := by
    have hp2 := pow_le_exp_mul 2 ha0 (sq_nonneg u)
    have hp4 := pow_le_exp_mul 4 ha0 (sq_nonneg u)
    have hinv : Real.exp (a0 * u ^ 2) * Real.exp (-a0 * u ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    have hu4_pos : 0 < u ^ 4 := by
      have : u ≠ 0 := fun h0 => by rw [h0, abs_zero] at hu_pos; linarith
      positivity
    rw [le_div_iff₀ hu4_pos]
    have hsum : (1 + u ^ 4) * u ^ 4 = (u ^ 2) ^ 2 + (u ^ 2) ^ 4 := by ring
    calc (1 + u ^ 4) * Real.exp (-a0 * u ^ 2) * u ^ 4
        = ((u ^ 2) ^ 2 + (u ^ 2) ^ 4) * Real.exp (-a0 * u ^ 2) := by linarith [hsum]
      _ ≤ (((2 / a0) ^ 2 + (4 / a0) ^ 4) * Real.exp (a0 * u ^ 2)) * Real.exp (-a0 * u ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (2 / a0) ^ 2 + (4 / a0) ^ 4 := by rw [mul_assoc, hinv, mul_one]
  have hru4 : 1 / ((h 1 ^ 2 + h 2 ^ 2) * u ^ 4) ≤ ‖h‖ ^ 2 / (|Δ 0| / 2) ^ 4 := by
    have heq : (h 1 ^ 2 + h 2 ^ 2) * u ^ 4 = (Δ 0 + h 0) ^ 4 / r ^ 2 := by
      dsimp only [u]; rw [div_pow, ← hr_sq]; field_simp [hr_pos.ne']
    rw [heq, one_div_div]
    have hden : (|Δ 0| / 2) ^ 4 ≤ (Δ 0 + h 0) ^ 4 := by
      have h1 : (|Δ 0| / 2) ^ 4 ≤ |Δ 0 + h 0| ^ 4 :=
        pow_le_pow_left₀ (by positivity) hy0_ge 4
      rwa [show |Δ 0 + h 0| ^ 4 = (Δ 0 + h 0) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at h1
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hr_pos.le hr_le_h 2) (by positivity) hden
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (mul_pos hκp hrsq_pos),
    abs_of_pos (Real.exp_pos _)]
  have hden_nn : 0 ≤ κ_min * (h 1 ^ 2 + h 2 ^ 2) := mul_nonneg hκmin.le hrsq_pos.le
  have hdiv1 : |chiMoment F S χ κ| / (κ * (h 1 ^ 2 + h 2 ^ 2)) ≤
      M_χ / (κ_min * (h 1 ^ 2 + h 2 ^ 2)) :=
    div_le_div₀ hMχ_nn hchi_abs (mul_pos hκmin hrsq_pos)
      (mul_le_mul_of_nonneg_right hκ.1 hrsq_pos.le)
  calc |chiMoment F S χ κ| / (κ * (h 1 ^ 2 + h 2 ^ 2)) *
          Real.exp (-F * (u ^ 2 / (2 * κ) + κ * (h 1 ^ 2 + h 2 ^ 2) / 2)) *
          |kernelTensorVec (u - κ * r) w₁ w₂ i| * |kernelTensorVec (u + κ * r) w₁ w₂ j|
      ≤ (M_χ / (κ_min * (h 1 ^ 2 + h 2 ^ 2))) * Real.exp (-a0 * u ^ 2) *
          (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)) := by
        have h1 := mul_le_mul hdiv1 hexp_le (Real.exp_pos _).le (div_nonneg hMχ_nn hden_nn)
        have h2 := mul_le_mul h1 hvec1 (abs_nonneg _)
          (mul_nonneg (div_nonneg hMχ_nn hden_nn) (Real.exp_pos _).le)
        exact mul_le_mul h2 hvec2 (abs_nonneg _)
          (mul_nonneg (mul_nonneg (div_nonneg hMχ_nn hden_nn) (Real.exp_pos _).le)
            (mul_nonneg zero_le_two (add_nonneg zero_le_one (sq_nonneg _))))
    _ ≤ (M_χ / (κ_min * (h 1 ^ 2 + h 2 ^ 2))) *
          (48 * (1 + κ_max ^ 4) * ((1 + u ^ 4) * Real.exp (-a0 * u ^ 2))) := by
        have h1 : Real.exp (-a0 * u ^ 2) *
            ((2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2))) ≤
            48 * (1 + κ_max ^ 4) * ((1 + u ^ 4) * Real.exp (-a0 * u ^ 2)) := by
          calc Real.exp (-a0 * u ^ 2) *
                  ((2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)))
              ≤ Real.exp (-a0 * u ^ 2) * (48 * (1 + κ_max ^ 4) * (1 + u ^ 4)) :=
                mul_le_mul_of_nonneg_left hprod_p (Real.exp_pos _).le
            _ = 48 * (1 + κ_max ^ 4) * ((1 + u ^ 4) * Real.exp (-a0 * u ^ 2)) := by ring
        calc (M_χ / (κ_min * (h 1 ^ 2 + h 2 ^ 2))) * Real.exp (-a0 * u ^ 2) *
                (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2))
            = (M_χ / (κ_min * (h 1 ^ 2 + h 2 ^ 2))) *
                (Real.exp (-a0 * u ^ 2) *
                  ((2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg hMχ_nn hden_nn)
    _ ≤ (M_χ / (κ_min * (h 1 ^ 2 + h 2 ^ 2))) *
          (48 * (1 + κ_max ^ 4) * (((2 / a0) ^ 2 + (4 / a0) ^ 4) / u ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu4_exp (by positivity))
          (div_nonneg hMχ_nn hden_nn)
    _ = (M_χ / κ_min) * (48 * (1 + κ_max ^ 4)) * ((2 / a0) ^ 2 + (4 / a0) ^ 4) *
          (1 / ((h 1 ^ 2 + h 2 ^ 2) * u ^ 4)) := by
        have hu_ne : u ≠ 0 := fun h0 => by rw [h0, abs_zero] at hu_pos; linarith
        field_simp [hκmin.ne', hrsq, hu_ne]
    _ ≤ (M_χ / κ_min) * (48 * (1 + κ_max ^ 4)) * ((2 / a0) ^ 2 + (4 / a0) ^ 4) *
          (‖h‖ ^ 2 / (|Δ 0| / 2) ^ 4) :=
        mul_le_mul_of_nonneg_left hru4 (by positivity)
    _ = ((M_χ / κ_min) * (48 * (1 + κ_max ^ 4)) *
          ((2 / a0) ^ 2 + (4 / a0) ^ 4) / (|Δ 0| / 2) ^ 4) * ‖h‖ ^ 2 := by ring

/-- On the punctured axis `Δ₁ = Δ₂ = 0, Δ₀ ≠ 0`, `frozenNormalKernel` vanishes faster than any
power of `‖h‖`, so it is Fréchet differentiable there with derivative `0`. -/
theorem hasFDerivAt_frozenNormalKernel_axis
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) {Δ : E3} (hΔ : Δ ≠ 0)
    (haxis : Δ 1 ^ 2 + Δ 2 ^ 2 = 0) :
    HasFDerivAt (frozenNormalKernel F a₁ a₂ b S χ i j) (0 : E3 →L[ℝ] ℝ) Δ := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin ((hbend 0).1.trans (hbend 0).2)
  have h1z : Δ 1 = 0 := by nlinarith [sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
  have h2z : Δ 2 = 0 := by nlinarith [sq_nonneg (Δ 1), sq_nonneg (Δ 2)]
  have h0ne : Δ 0 ≠ 0 := by
    intro h0; apply hΔ; ext k; fin_cases k <;> assumption
  have hd0_pos : 0 < |Δ 0| := abs_pos.2 h0ne
  have hKΔ : frozenNormalKernel F a₁ a₂ b S χ i j Δ = 0 := by
    unfold frozenNormalKernel; simp [haxis]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [hKΔ, sub_zero, zero_apply]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  set M_χ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1
  set a0 : ℝ := F / (2 * κ_max)
  have ha0 : 0 < a0 := by positivity
  set C_ax : ℝ := (M_χ / κ_min) * (48 * (1 + κ_max ^ 4)) *
      ((2 / a0) ^ 2 + (4 / a0) ^ 4) / (|Δ 0| / 2) ^ 4
  have hCax_pos : 0 < C_ax := by positivity
  set δ : ℝ := min (min (|Δ 0| / 2) 1) (c / (2 * C_ax))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) one_pos) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_d0 : ‖h‖ < |Δ 0| / 2 := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
  have hh_1 : ‖h‖ < 1 := lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _))
  have hh_c : ‖h‖ < c / (2 * C_ax) := lt_of_lt_of_le hh (min_le_right _ _)
  rw [Real.norm_eq_abs]
  by_cases hrsq : h 1 ^ 2 + h 2 ^ 2 = 0
  · have hz : frozenNormalKernel F a₁ a₂ b S χ i j (Δ + h) = 0 := by
      unfold frozenNormalKernel
      have hy1 : (Δ + h) 1 = h 1 := by simp [h1z]
      have hy2 : (Δ + h) 2 = h 2 := by simp [h2z]
      simp [hy1, hy2, hrsq]
    rw [hz, abs_zero]; positivity
  · have hbd := axis_kernel_bound hF hκmin hS hbend hχ_cont i j h1z h2z hd0_pos rfl rfl
      hh_d0 hh_1 hrsq
    have hle : C_ax * ‖h‖ ≤ c / 2 := by
      have := mul_le_mul_of_nonneg_left hh_c.le hCax_pos.le
      have heq : C_ax * (c / (2 * C_ax)) = c / 2 := by field_simp [hCax_pos.ne']
      linarith
    have hsq_le : C_ax * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
      calc C_ax * ‖h‖ ^ 2 = (C_ax * ‖h‖) * ‖h‖ := by ring
        _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
    exact hbd.trans hsq_le

private lemma norm_proj_E3 (k : Fin 3) : ‖coordCLM k‖ ≤ 1 := norm_coordCLM k

private lemma abs_chiMomentDeriv_le {F κ_min κ_max S κ : ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S) (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    |∫ lam in (-S)..S,
        χ lam ^ 2 * (-(F * lam ^ 2 / (2 * κ ^ 2))) * Real.exp (F * lam ^ 2 / (2 * κ))| ≤
      (F * S ^ 2 / (2 * κ_min ^ 2)) *
        (Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1) := by
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have hSle : -S ≤ S := by linarith
  have hchi_bd := chiMoment_bounds hF hκmin hS hκlo hκhi hχ_cont
  have hi : IntervalIntegrable (fun lam : ℝ =>
      (F * S ^ 2 / (2 * κ_min ^ 2)) *
        (χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ)))) volume (-S) S :=
    (((hχ_cont.pow 2).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.pow 2)).div_const _))).const_mul
      _).intervalIntegrable _ _
  calc |∫ lam in (-S)..S,
          χ lam ^ 2 * (-(F * lam ^ 2 / (2 * κ ^ 2))) * Real.exp (F * lam ^ 2 / (2 * κ))|
      = ‖∫ lam in (-S)..S,
          χ lam ^ 2 * (-(F * lam ^ 2 / (2 * κ ^ 2))) * Real.exp (F * lam ^ 2 / (2 * κ))‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ lam in (-S)..S, (F * S ^ 2 / (2 * κ_min ^ 2)) *
          (χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hSle (.of_forall fun lam hlam => ?_) hi
        have hlam2 : lam ^ 2 ≤ S ^ 2 := by nlinarith [hlam.1, hlam.2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (χ lam)),
          abs_of_nonneg (by positivity : 0 ≤ F * lam ^ 2 / (2 * κ ^ 2)),
          abs_of_pos (Real.exp_pos _)]
        have hfrac : F * lam ^ 2 / (2 * κ ^ 2) ≤ F * S ^ 2 / (2 * κ_min ^ 2) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfrac (sq_nonneg (χ lam)))
          (Real.exp_pos (F * lam ^ 2 / (2 * κ))).le
        linarith
    _ = (F * S ^ 2 / (2 * κ_min ^ 2)) * chiMoment F S χ κ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (F * S ^ 2 / (2 * κ_min ^ 2)) *
          (Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hchi_bd.2]) (by positivity)

private lemma kernel_fderiv_f2_aux
    {F κ_min κ_max B_κ K_E C_E rsq r κ u : ℝ} {κfn : E3 → ℝ}
    {drsq dκ du : E3 →L[ℝ] ℝ} {Δ : E3}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hκmax : 0 < κ_max) (hBκ_nn : 0 ≤ B_κ)
    (hKE_eq : K_E = 1 + 2 * κ_max + 2 / κ_min)
    (hCE_eq : C_E = (2 / κ_min + B_κ / (2 * κ_min ^ 2) + B_κ / 2 + κ_max) * K_E)
    (hr_pos : 0 < r) (hr_sq : r ^ 2 = rsq) (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max)
    (hκfn_eq : κfn Δ = κ) (hu_eq : Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) = u)
    (hrsq_eq : Δ 1 ^ 2 + Δ 2 ^ 2 = rsq)
    (hdrsq : HasFDerivAt (fun y : E3 => y 1 ^ 2 + y 2 ^ 2) drsq Δ)
    (hnorm_drsq : ‖drsq‖ ≤ 2 * r)
    (hdκ : HasFDerivAt κfn dκ Δ) (hnorm_dκ : ‖dκ‖ ≤ B_κ / r)
    (hdu : HasFDerivAt (fun y : E3 => y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) du Δ)
    (hnorm_du : ‖du‖ ≤ (1 + |u|) / r) :
    let E : ℝ := u ^ 2 / (2 * κ) + κ * rsq / 2
    u ^ 2 ≤ K_E * E ∧ r ^ 2 ≤ K_E * E ∧ |u| ≤ K_E * (1 + E) ∧ r ≤ K_E * (1 + E) ∧
      ∃ df2 : E3 →L[ℝ] ℝ,
        HasFDerivAt (fun y : E3 => Real.exp (-F *
          ((y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) ^ 2 / (2 * κfn y) +
            κfn y * (y 1 ^ 2 + y 2 ^ 2) / 2))) df2 Δ ∧
        ‖df2‖ ≤ F * C_E * (1 + E) * Real.exp (-F * E) / r := by
  intro E
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have hrsq_pos : 0 < rsq := by rw [← hr_sq]; exact sq_pos_of_pos hr_pos
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hKE_ge1 : 1 ≤ K_E := by rw [hKE_eq]; linarith [show 0 ≤ 2 * κ_max + 2 / κ_min by positivity]
  have hu2_le : u ^ 2 ≤ K_E * E := by
    have h1 : u ^ 2 / (2 * κ_max) ≤ E := by
      have h1a : u ^ 2 / (2 * κ_max) ≤ u ^ 2 / (2 * κ) :=
        div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
      dsimp only [E]; linarith [show 0 ≤ κ * rsq / 2 by positivity]
    have h2 : u ^ 2 ≤ 2 * κ_max * E :=
      ((div_le_iff₀ (show 0 < 2 * κ_max by positivity)).1 h1).trans_eq (by ring)
    have h3 : 2 * κ_max ≤ K_E := by rw [hKE_eq]; linarith [show 0 ≤ 1 + 2 / κ_min by positivity]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 hE_nn)
  have hr2_le : r ^ 2 ≤ K_E * E := by
    have h1 : κ_min * r ^ 2 / 2 ≤ E := by
      have h1a : κ_min * r ^ 2 / 2 ≤ κ * rsq / 2 := by
        rw [← hr_sq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκlo (sq_nonneg r))
          (by norm_num)
      dsimp only [E]; linarith [show 0 ≤ u ^ 2 / (2 * κ) by positivity]
    have h2 : r ^ 2 ≤ (2 / κ_min) * E := by
      have h2a := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / κ_min by positivity)
      have heq : 2 / κ_min * (κ_min * r ^ 2 / 2) = r ^ 2 := by field_simp [hκmin.ne']
      linarith
    have h3 : 2 / κ_min ≤ K_E := by rw [hKE_eq]; linarith [show 0 ≤ 1 + 2 * κ_max by positivity]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 hE_nn)
  have hu_le : |u| ≤ K_E * (1 + E) := by
    calc |u| ≤ 1 + u ^ 2 := abs_le_one_add_sq u
      _ ≤ K_E + K_E * E := add_le_add hKE_ge1 hu2_le
      _ = K_E * (1 + E) := by ring
  have hr_le : r ≤ K_E * (1 + E) := by
    calc r ≤ |r| := le_abs_self r
      _ ≤ 1 + r ^ 2 := abs_le_one_add_sq r
      _ ≤ K_E + K_E * E := add_le_add hKE_ge1 hr2_le
      _ = K_E * (1 + E) := by ring
  refine ⟨hu2_le, hr2_le, hu_le, hr_le, ?_⟩
  let Efn : E3 → ℝ := fun y =>
    (y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) ^ 2 / (2 * κfn y) + κfn y * (y 1 ^ 2 + y 2 ^ 2) / 2
  have hEfn_eq : Efn Δ = E := by dsimp only [Efn, E]; rw [hu_eq, hκfn_eq, hrsq_eq]
  have hdE1 : HasFDerivAt (fun y : E3 => (y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) ^ 2 / (2 * κfn y))
      ((1 / (2 * κ) ^ 2) • ((2 * κ) • ((2 * u) • du) - u ^ 2 • ((2 : ℝ) • dκ))) Δ := by
    have h := hasFDerivAt_div_real (hasFDerivAt_sq_real hdu) (hdκ.const_mul 2)
      (by rw [hκfn_eq]; positivity)
    rwa [hu_eq, hκfn_eq] at h
  have hdE2 : HasFDerivAt (fun y : E3 => κfn y * (y 1 ^ 2 + y 2 ^ 2) / 2)
      ((1 / 2 : ℝ) • (κ • drsq + rsq • dκ)) Δ := by
    have h := hasFDerivAt_div_const_real (hdκ.mul hdrsq) 2
    rwa [hκfn_eq, hrsq_eq] at h
  set dE : E3 →L[ℝ] ℝ :=
    (1 / (2 * κ) ^ 2) • ((2 * κ) • ((2 * u) • du) - u ^ 2 • ((2 : ℝ) • dκ)) +
      (1 / 2 : ℝ) • (κ • drsq + rsq • dκ)
  have hdE : HasFDerivAt Efn dE Δ := hdE1.add hdE2
  have hnorm_dE : ‖dE‖ ≤ C_E * (1 + E) / r := by
    have h1 : ‖(2 * κ) • ((2 * u) • du) - u ^ 2 • ((2 : ℝ) • dκ)‖ / (2 * κ) ^ 2 ≤
        (2 / κ_min + B_κ / (2 * κ_min ^ 2)) * (K_E * (1 + E)) / r := by
      have hnum : ‖(2 * κ) • ((2 * u) • du) - u ^ 2 • ((2 : ℝ) • dκ)‖ ≤
          (4 * κ * (|u| * (1 + |u|)) + 2 * u ^ 2 * B_κ) / r := by
        calc _ ≤ ‖(2 * κ) • ((2 * u) • du)‖ + ‖u ^ 2 • ((2 : ℝ) • dκ)‖ := norm_sub_le _ _
          _ = (2 * κ) * (2 * |u| * ‖du‖) + u ^ 2 * (2 * ‖dκ‖) := by
              rw [norm_smul, norm_smul, norm_smul, norm_smul,
                Real.norm_of_nonneg (by positivity : 0 ≤ 2 * κ),
                Real.norm_of_nonneg (sq_nonneg u),
                Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
                Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
          _ ≤ (2 * κ) * (2 * |u| * ((1 + |u|) / r)) + u ^ 2 * (2 * (B_κ / r)) :=
              add_le_add (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hnorm_du (by positivity)) (by positivity))
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_dκ (by norm_num))
                  (sq_nonneg u))
          _ = (4 * κ * (|u| * (1 + |u|)) + 2 * u ^ 2 * B_κ) / r := by ring
      have hu1u : |u| * (1 + |u|) ≤ 2 * (K_E * (1 + E)) := by
        have hsq_u : |u| * (1 + |u|) = |u| + u ^ 2 := by rw [mul_add, mul_one, ← sq, sq_abs]
        have hle1 : |u| + u ^ 2 ≤ 1 + 2 * u ^ 2 := by linarith [abs_le_one_add_sq u]
        linarith [hKE_ge1, hu2_le]
      have hu2_1E : u ^ 2 ≤ K_E * (1 + E) := by linarith [hu2_le, hKE_ge1]
      calc _ ≤ ((4 * κ * (2 * (K_E * (1 + E))) + 2 * (K_E * (1 + E)) * B_κ) / r) /
              (2 * κ) ^ 2 := by
            refine div_le_div_of_nonneg_right (hnum.trans ?_) (sq_nonneg _)
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            exact add_le_add (mul_le_mul_of_nonneg_left hu1u (by linarith))
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hu2_1E (by norm_num)) hBκ_nn)
        _ = (2 / κ + B_κ / (2 * κ ^ 2)) * (K_E * (1 + E)) / r := by
            field_simp [hκp.ne', hr_pos.ne']; ring
        _ ≤ (2 / κ_min + B_κ / (2 * κ_min ^ 2)) * (K_E * (1 + E)) / r := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              hr_pos.le
            have ha := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hκmin hκlo
            have hκ2 : 2 * κ_min ^ 2 ≤ 2 * κ ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκmin.le hκlo 2) (by norm_num)
            have hb' := div_le_div_of_nonneg_left hBκ_nn (by positivity) hκ2
            linarith
    have h2 : ‖(1 / 2 : ℝ) • (κ • drsq + rsq • dκ)‖ ≤
        (B_κ / 2 + κ_max) * (K_E * (1 + E)) / r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * ‖κ • drsq + rsq • dκ‖
          ≤ (1 / 2 : ℝ) * (κ * ‖drsq‖ + rsq * ‖dκ‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖κ • drsq + rsq • dκ‖
                ≤ ‖κ • drsq‖ + ‖rsq • dκ‖ := norm_add_le _ _
              _ = κ * ‖drsq‖ + rsq * ‖dκ‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg hκp.le,
                    Real.norm_of_nonneg hrsq_pos.le]
        _ ≤ (1 / 2 : ℝ) * (κ_max * (2 * r) + r ^ 2 * (B_κ / r)) := by
            rw [← hr_sq]
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hκhi hnorm_drsq (norm_nonneg _) hκmax.le)
              (mul_le_mul_of_nonneg_left hnorm_dκ (sq_nonneg r))) (by positivity)
        _ = (B_κ / 2 + κ_max) * r ^ 2 / r := by field_simp [hr_pos.ne']; ring
        _ ≤ (B_κ / 2 + κ_max) * (K_E * (1 + E)) / r := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
              hr_pos.le
            linarith [hr2_le, hKE_ge1]
    have htri : ‖dE‖ ≤
        ‖(2 * κ) • ((2 * u) • du) - u ^ 2 • ((2 : ℝ) • dκ)‖ / (2 * κ) ^ 2 +
        ‖(1 / 2 : ℝ) • (κ • drsq + rsq • dκ)‖ := by
      have hstep := norm_add_le
        ((1 / (2 * κ) ^ 2) • ((2 * κ) • ((2 * u) • du) - u ^ 2 • ((2 : ℝ) • dκ)))
        ((1 / 2 : ℝ) • (κ • drsq + rsq • dκ))
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div] at hstep
      exact hstep
    rw [hCE_eq]
    calc ‖dE‖ ≤ (2 / κ_min + B_κ / (2 * κ_min ^ 2)) * (K_E * (1 + E)) / r +
            (B_κ / 2 + κ_max) * (K_E * (1 + E)) / r := by linarith [htri, h1, h2]
      _ = (2 / κ_min + B_κ / (2 * κ_min ^ 2) + B_κ / 2 + κ_max) * K_E * (1 + E) / r := by ring
  refine ⟨Real.exp (-F * E) • ((-F) • dE), ?_, ?_⟩
  · have h := (Real.hasDerivAt_exp (-F * Efn Δ)).comp_hasFDerivAt Δ (hdE.const_mul (-F))
    rwa [hEfn_eq] at h
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_eq_abs, abs_neg, abs_of_pos hF]
    calc Real.exp (-F * E) * (F * ‖dE‖)
        = (Real.exp (-F * E) * F) * ‖dE‖ := by ring
      _ ≤ (Real.exp (-F * E) * F) * (C_E * (1 + E) / r) :=
          mul_le_mul_of_nonneg_left hnorm_dE (by positivity)
      _ = F * C_E * (1 + E) * Real.exp (-F * E) / r := by ring

private lemma kernel_fderiv_vec_aux
    {κ_min κ_max B_κ K_E C_v rsq r w₁ w₂ κ u s : ℝ} {κfn : E3 → ℝ}
    {dr dw1 dw2 dκ du : E3 →L[ℝ] ℝ} {Δ : E3}
    (hκmin : 0 < κ_min) (hκmax : 0 < κ_max) (hBκ_nn : 0 ≤ B_κ)
    (hKE_eq : K_E = 1 + 2 * κ_max + 2 / κ_min)
    (hCv_eq : C_v = 4 * (2 + κ_max) * (2 + B_κ + κ_max) * K_E ^ 2 + 16 * (1 + κ_max) * K_E)
    (hr_pos : 0 < r) (hr_sq : r ^ 2 = rsq) (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max)
    (hw1 : |w₁| ≤ 1) (hw2 : |w₂| ≤ 1)
    (hκfn_eq : κfn Δ = κ) (hu_eq : Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) = u)
    (hr_eq : Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) = r)
    (hw1_eq : Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) = w₁)
    (hw2_eq : Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) = w₂)
    (hdr : HasFDerivAt (fun y : E3 => Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) dr Δ) (hnorm_dr : ‖dr‖ ≤ 1)
    (hdw1 : HasFDerivAt (fun y : E3 => y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) dw1 Δ)
    (hnorm_dw1 : ‖dw1‖ ≤ 2 / r)
    (hdw2 : HasFDerivAt (fun y : E3 => y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) dw2 Δ)
    (hnorm_dw2 : ‖dw2‖ ≤ 2 / r)
    (hdκ : HasFDerivAt κfn dκ Δ) (hnorm_dκ : ‖dκ‖ ≤ B_κ / r)
    (hdu : HasFDerivAt (fun y : E3 => y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) du Δ)
    (hnorm_du : ‖du‖ ≤ (1 + |u|) / r)
    (hu2_le : u ^ 2 ≤ K_E * (u ^ 2 / (2 * κ) + κ * rsq / 2))
    (hu_le : |u| ≤ K_E * (1 + (u ^ 2 / (2 * κ) + κ * rsq / 2)))
    (hr_le : r ≤ K_E * (1 + (u ^ 2 / (2 * κ) + κ * rsq / 2)))
    (hs : |s| = 1) (k : Fin 6) :
    let E : ℝ := u ^ 2 / (2 * κ) + κ * rsq / 2
    ∃ df : E3 →L[ℝ] ℝ,
      HasFDerivAt (fun y : E3 =>
        kernelTensorVec (y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2) +
          s * κfn y * Real.sqrt (y 1 ^ 2 + y 2 ^ 2))
          (y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) k) df Δ ∧
      |kernelTensorVec (u + s * κ * r) w₁ w₂ k| ≤ 4 * K_E * (1 + E) ∧
      ‖df‖ ≤ C_v * (1 + E) ^ 2 / r := by
  intro E
  change u ^ 2 ≤ K_E * E at hu2_le
  change |u| ≤ K_E * (1 + E) at hu_le
  change r ≤ K_E * (1 + E) at hr_le
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have hrsq_pos : 0 < rsq := by rw [← hr_sq]; exact sq_pos_of_pos hr_pos
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hKE1 : 1 ≤ K_E := by rw [hKE_eq]; linarith [show 0 ≤ 2 * κ_max + 2 / κ_min by positivity]
  set v : ℝ := u + s * κ * r
  have hv_abs : |v| ≤ (1 + κ_max) * K_E * (1 + E) := by
    calc |u + s * κ * r|
        ≤ |u| + |s * κ * r| := abs_add_le _ _
      _ = |u| + κ * r := by
          rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hκp, abs_of_pos hr_pos]
      _ ≤ K_E * (1 + E) + κ_max * (K_E * (1 + E)) :=
          add_le_add hu_le (mul_le_mul hκhi hr_le hr_pos.le hκmax.le)
      _ = (1 + κ_max) * K_E * (1 + E) := by ring
  have hf_abs : |kernelTensorVec v w₁ w₂ k| ≤ 4 * K_E * (1 + E) := by
    have h1 := abs_kernelTensorVec_le (v := v) hw1 hw2 k
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
    have hsq : v ^ 2 ≤ 2 * (u ^ 2 + (κ * r) ^ 2) := by
      have hnn : 0 ≤ (u - s * κ * r) ^ 2 := sq_nonneg _
      have hid : v ^ 2 + (u - s * κ * r) ^ 2 = 2 * (u ^ 2 + s ^ 2 * (κ * r) ^ 2) := by
        dsimp only [v]; ring
      rw [hs2, one_mul] at hid
      linarith
    have hsum_E : u ^ 2 + (κ * r) ^ 2 ≤ 2 * κ_max * E := by
      have h1a : u ^ 2 + (κ * r) ^ 2 = (2 * κ) * E := by
        dsimp only [E]; rw [← hr_sq]; field_simp [hκp.ne']
      rw [h1a]
      exact mul_le_mul_of_nonneg_right (by linarith) hE_nn
    have h2k : 2 * κ_max ≤ K_E := by rw [hKE_eq]; linarith [show 0 ≤ 1 + 2 / κ_min by positivity]
    have hsum_ke : u ^ 2 + (κ * r) ^ 2 ≤ K_E * E :=
      hsum_E.trans (mul_le_mul_of_nonneg_right h2k hE_nn)
    linarith [h1, hsq, hsum_ke, hKE1]
  set dv_sc : E3 →L[ℝ] ℝ := du + ((s * κ) • dr + r • (s • dκ))
  have hdv_fn : HasFDerivAt (fun y : E3 =>
      y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2) + s * κfn y * Real.sqrt (y 1 ^ 2 + y 2 ^ 2))
      dv_sc Δ := by
    have h := hdu.add ((hdκ.const_mul s).mul hdr)
    rwa [hκfn_eq, hr_eq] at h
  have hnorm_dv_sc : ‖dv_sc‖ ≤ (2 + B_κ + κ_max) * K_E * (1 + E) / r := by
    have htri : ‖dv_sc‖ ≤ ‖du‖ + κ * ‖dr‖ + r * ‖dκ‖ := by
      calc ‖du + ((s * κ) • dr + r • (s • dκ))‖
          ≤ ‖du‖ + (‖(s * κ) • dr‖ + ‖r • (s • dκ)‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ = ‖du‖ + κ * ‖dr‖ + r * ‖dκ‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
              abs_of_pos hκp, abs_of_pos hr_pos]; ring
    have h1 : ‖du‖ + κ * ‖dr‖ + r * ‖dκ‖ ≤ (1 + |u|) / r + κ_max + B_κ := by
      have hrdk : r * ‖dκ‖ ≤ B_κ := by
        calc r * ‖dκ‖ ≤ r * (B_κ / r) := mul_le_mul_of_nonneg_left hnorm_dκ hr_pos.le
          _ = B_κ := by field_simp [hr_pos.ne']
      linarith [hnorm_du, mul_le_mul hκhi hnorm_dr (norm_nonneg _) hκmax.le, hrdk]
    have h2 : (1 + |u|) / r + κ_max + B_κ ≤ (2 + B_κ + κ_max) * K_E * (1 + E) / r := by
      have hnum : (1 + |u|) + (κ_max + B_κ) * r ≤ (2 + B_κ + κ_max) * K_E * (1 + E) := by
        have h1_le : 1 ≤ K_E * (1 + E) :=
          hKE1.trans (le_mul_of_one_le_right (by linarith) (by linarith))
        have hmul_r := mul_le_mul_of_nonneg_left hr_le (show 0 ≤ κ_max + B_κ by linarith)
        have heq : (2 + B_κ + κ_max) * K_E * (1 + E) =
            K_E * (1 + E) + K_E * (1 + E) + (κ_max + B_κ) * (K_E * (1 + E)) := by ring
        linarith
      calc (1 + |u|) / r + κ_max + B_κ
          = ((1 + |u|) + (κ_max + B_κ) * r) / r := by field_simp [hr_pos.ne']; ring
        _ ≤ (2 + B_κ + κ_max) * K_E * (1 + E) / r :=
            div_le_div_of_nonneg_right hnum hr_pos.le
    exact htri.trans (h1.trans h2)
  have hs2_le : Real.sqrt 2 ≤ 2 := sqrt_two_le_two
  have h1E_ge : 1 ≤ 1 + E := by linarith
  have h1E_sq : 1 + E ≤ (1 + E) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by linarith) h1E_ge
  have hCv_ge1 : 16 * (1 + κ_max) * K_E ≤ C_v := by
    rw [hCv_eq]; linarith [show 0 ≤ 4 * (2 + κ_max) * (2 + B_κ + κ_max) * K_E ^ 2 by positivity]
  have hCv_nn : 0 ≤ C_v := by
    have h16 : 0 ≤ 16 * (1 + κ_max) * K_E := by
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  have h8_le_Cv : 8 ≤ C_v * (1 + E) ^ 2 := by
    have h16_ge : (8 : ℝ) ≤ 16 * (1 + κ_max) * K_E := by
      calc (8 : ℝ) ≤ 16 * 1 * 1 := by norm_num
        _ ≤ 16 * (1 + κ_max) * K_E :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              hKE1 zero_le_one (by linarith)
    calc (8 : ℝ) ≤ C_v := h16_ge.trans hCv_ge1
      _ ≤ C_v * (1 + E) ^ 2 := le_mul_of_one_le_right hCv_nn (h1E_ge.trans h1E_sq)
  have hcoeff_le_Cv : 4 * (1 + κ_max) * K_E + 2 * (2 + B_κ + κ_max) * K_E ≤ C_v := by
    rw [hCv_eq]
    have h1 : 4 * (1 + κ_max) * K_E ≤ 16 * (1 + κ_max) * K_E := by
      have : 0 ≤ (1 + κ_max) * K_E := mul_nonneg (by linarith) (by linarith)
      linarith
    have h2 : 2 * (2 + B_κ + κ_max) * K_E ≤ 4 * (2 + κ_max) * (2 + B_κ + κ_max) * K_E ^ 2 := by
      have hKE_sq : K_E ≤ K_E ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hKE1
      have h42 : 2 ≤ 4 * (2 + κ_max) := by linarith
      calc 2 * (2 + B_κ + κ_max) * K_E
          = (2 * (2 + B_κ + κ_max)) * K_E := by ring
        _ ≤ (4 * (2 + κ_max) * (2 + B_κ + κ_max)) * K_E ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h42 (by linarith)) hKE_sq (by linarith)
              (by positivity)
        _ = 4 * (2 + κ_max) * (2 + B_κ + κ_max) * K_E ^ 2 := by ring
    linarith
  have hv_eval : Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) +
      s * κfn Δ * Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) = v := by rw [hu_eq, hκfn_eq, hr_eq]
  fin_cases k
  · refine ⟨(2 * v) • dv_sc, ?_, hf_abs, ?_⟩
    · have h := hasFDerivAt_sq_real hdv_fn
      rw [hv_eval] at h
      simpa [kernelTensorVec] using h
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      calc 2 * |v| * ‖dv_sc‖
          ≤ 2 * ((1 + κ_max) * K_E * (1 + E)) * ((2 + B_κ + κ_max) * K_E * (1 + E) / r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hv_abs (by norm_num)) hnorm_dv_sc
              (norm_nonneg _) (by positivity)
        _ = (2 * (1 + κ_max) * (2 + B_κ + κ_max) * K_E ^ 2) * (1 + E) ^ 2 / r := by ring
        _ ≤ C_v * (1 + E) ^ 2 / r := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
              hr_pos.le
            rw [hCv_eq]
            have hnn1 : 0 ≤ (2 + B_κ + κ_max) * K_E ^ 2 := by positivity
            have hnn2 : 0 ≤ 16 * (1 + κ_max) * K_E := by positivity
            nlinarith only [hnn1, hnn2, hκmax]
  · refine ⟨(2 * w₁) • dw1, ?_, hf_abs, ?_⟩
    · have h := hasFDerivAt_sq_real hdw1
      rw [hw1_eq] at h
      simpa [kernelTensorVec] using h
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      calc 2 * |w₁| * ‖dw1‖ ≤ 2 * 1 * (2 / r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw1 (by norm_num)) hnorm_dw1
              (norm_nonneg _) (by norm_num)
        _ = 4 / r := by ring
        _ ≤ C_v * (1 + E) ^ 2 / r := by
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            linarith [h8_le_Cv]
  · refine ⟨(2 * w₂) • dw2, ?_, hf_abs, ?_⟩
    · have h := hasFDerivAt_sq_real hdw2
      rw [hw2_eq] at h
      simpa [kernelTensorVec] using h
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      calc 2 * |w₂| * ‖dw2‖ ≤ 2 * 1 * (2 / r) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw2 (by norm_num)) hnorm_dw2
              (norm_nonneg _) (by norm_num)
        _ = 4 / r := by ring
        _ ≤ C_v * (1 + E) ^ 2 / r := by
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            linarith [h8_le_Cv]
  · refine ⟨Real.sqrt 2 • (v • dw1 + w₁ • dv_sc), ?_, hf_abs, ?_⟩
    · have h := (hdv_fn.mul hdw1).const_mul (Real.sqrt 2)
      rw [hv_eval, hw1_eq] at h
      simpa [kernelTensorVec] using h
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have htri : ‖v • dw1 + w₁ • dv_sc‖ ≤ |v| * ‖dw1‖ + |w₁| * ‖dv_sc‖ := by
        calc _ ≤ ‖v • dw1‖ + ‖w₁ • dv_sc‖ := norm_add_le _ _
          _ = |v| * ‖dw1‖ + |w₁| * ‖dv_sc‖ := by simp only [norm_smul, Real.norm_eq_abs]
      calc Real.sqrt 2 * ‖v • dw1 + w₁ • dv_sc‖
          ≤ 2 * (|v| * ‖dw1‖ + |w₁| * ‖dv_sc‖) :=
            mul_le_mul hs2_le htri (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (((1 + κ_max) * K_E * (1 + E)) * (2 / r) +
              1 * ((2 + B_κ + κ_max) * K_E * (1 + E) / r)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hv_abs hnorm_dw1 (norm_nonneg _) (by positivity))
              (mul_le_mul hw1 hnorm_dv_sc (norm_nonneg _) zero_le_one)) (by norm_num)
        _ = (4 * (1 + κ_max) * K_E + 2 * (2 + B_κ + κ_max) * K_E) * (1 + E) / r := by ring
        _ ≤ C_v * (1 + E) ^ 2 / r := by
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            exact mul_le_mul hcoeff_le_Cv h1E_sq (by positivity) hCv_nn
  · refine ⟨Real.sqrt 2 • (v • dw2 + w₂ • dv_sc), ?_, hf_abs, ?_⟩
    · have h := (hdv_fn.mul hdw2).const_mul (Real.sqrt 2)
      rw [hv_eval, hw2_eq] at h
      simpa [kernelTensorVec] using h
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have htri : ‖v • dw2 + w₂ • dv_sc‖ ≤ |v| * ‖dw2‖ + |w₂| * ‖dv_sc‖ := by
        calc _ ≤ ‖v • dw2‖ + ‖w₂ • dv_sc‖ := norm_add_le _ _
          _ = |v| * ‖dw2‖ + |w₂| * ‖dv_sc‖ := by simp only [norm_smul, Real.norm_eq_abs]
      calc Real.sqrt 2 * ‖v • dw2 + w₂ • dv_sc‖
          ≤ 2 * (|v| * ‖dw2‖ + |w₂| * ‖dv_sc‖) :=
            mul_le_mul hs2_le htri (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (((1 + κ_max) * K_E * (1 + E)) * (2 / r) +
              1 * ((2 + B_κ + κ_max) * K_E * (1 + E) / r)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hv_abs hnorm_dw2 (norm_nonneg _) (by positivity))
              (mul_le_mul hw2 hnorm_dv_sc (norm_nonneg _) zero_le_one)) (by norm_num)
        _ = (4 * (1 + κ_max) * K_E + 2 * (2 + B_κ + κ_max) * K_E) * (1 + E) / r := by ring
        _ ≤ C_v * (1 + E) ^ 2 / r := by
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            exact mul_le_mul hcoeff_le_Cv h1E_sq (by positivity) hCv_nn
  · refine ⟨Real.sqrt 2 • (w₁ • dw2 + w₂ • dw1), ?_, hf_abs, ?_⟩
    · have h := (hdw1.mul hdw2).const_mul (Real.sqrt 2)
      rw [hw1_eq, hw2_eq] at h
      simpa [kernelTensorVec] using h
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      have htri : ‖w₁ • dw2 + w₂ • dw1‖ ≤ 4 / r := by
        calc _ ≤ ‖w₁ • dw2‖ + ‖w₂ • dw1‖ := norm_add_le _ _
          _ = |w₁| * ‖dw2‖ + |w₂| * ‖dw1‖ := by simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * (2 / r) + 1 * (2 / r) :=
              add_le_add (mul_le_mul hw1 hnorm_dw2 (norm_nonneg _) zero_le_one)
                (mul_le_mul hw2 hnorm_dw1 (norm_nonneg _) zero_le_one)
          _ = 4 / r := by ring
      calc Real.sqrt 2 * ‖w₁ • dw2 + w₂ • dw1‖ ≤ 2 * (4 / r) :=
            mul_le_mul hs2_le htri (norm_nonneg _) (by norm_num)
        _ = 8 / r := by ring
        _ ≤ C_v * (1 + E) ^ 2 / r := by
            refine div_le_div_of_nonneg_right ?_ hr_pos.le
            linarith [h8_le_Cv]

private lemma kernel_fderiv_leibniz_tail
    {F κ_min M_χ C₁ K_E C_E C_v aE C_pre C κ r u d0 dnorm a1 a2 a3 a4 : ℝ}
    {df1 df2 df3 df4 : E3 →L[ℝ] ℝ}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hMχ_nn : 0 ≤ M_χ) (hC1_nn : 0 ≤ C₁)
    (hKE1 : 1 ≤ K_E) (hCE_nn : 0 ≤ C_E) (hCv_nn : 0 ≤ C_v)
    (haE_eq : aE = F / 2)
    (hCpre_eq : C_pre = (C₁ * (16 * K_E ^ 2) + (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) +
      2 * (M_χ / κ_min) * (4 * K_E * C_v)) * (32 * K_E ^ 2))
    (hC_eq : C = C_pre * (1 + (5 / aE) ^ 5) * Real.exp (F / (8 * κ_min)))
    (hκlo : κ_min ≤ κ) (hr_pos : 0 < r) (hd0 : d0 = u * r)
    (hdnorm_pos : 0 < dnorm) (hdnorm_sq : dnorm ^ 2 = d0 ^ 2 + r ^ 2)
    (ha1 : |a1| ≤ M_χ / (κ_min * r ^ 2))
    (ha2 : |a2| = Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)))
    (ha3 : |a3| ≤ 4 * K_E * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)))
    (ha4 : |a4| ≤ 4 * K_E * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)))
    (hdf1 : ‖df1‖ ≤ C₁ / r ^ 3)
    (hdf2 : ‖df2‖ ≤ F * C_E * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
      Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) / r)
    (hdf3 : ‖df3‖ ≤ C_v * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ^ 2 / r)
    (hdf4 : ‖df4‖ ≤ C_v * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ^ 2 / r)
    (hu2_le : u ^ 2 ≤ K_E * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) :
    ‖(a1 * a2 * a3) • df4 + a4 • ((a1 * a2) • df3 + a3 • (a1 • df2 + a2 • df1))‖ ≤
      C * Real.exp (-(F / 4) * dnorm) / dnorm ^ 3 := by
  set E : ℝ := u ^ 2 / (2 * κ) + κ * r ^ 2 / 2
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have haE_pos : 0 < aE := by rw [haE_eq]; positivity
  have hKE_pos : 0 < K_E := by linarith
  have hleib :
      ‖(a1 * a2 * a3) • df4 + a4 • ((a1 * a2) • df3 + a3 • (a1 • df2 + a2 • df1))‖ ≤
      (C₁ * (16 * K_E ^ 2) + (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) +
        2 * (M_χ / κ_min) * (4 * K_E * C_v)) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
    have htri :
        ‖(a1 * a2 * a3) • df4 + a4 • ((a1 * a2) • df3 + a3 • (a1 • df2 + a2 • df1))‖ ≤
        |a1| * |a2| * |a3| * ‖df4‖ + |a4| * (|a1| * |a2| * ‖df3‖ +
          |a3| * (|a1| * ‖df2‖ + |a2| * ‖df1‖)) := by
      calc _ ≤ ‖(a1 * a2 * a3) • df4‖ +
              ‖a4 • ((a1 * a2) • df3 + a3 • (a1 • df2 + a2 • df1))‖ := norm_add_le _ _
        _ = |a1| * |a2| * |a3| * ‖df4‖ +
              |a4| * ‖(a1 * a2) • df3 + a3 • (a1 • df2 + a2 • df1)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
        _ ≤ |a1| * |a2| * |a3| * ‖df4‖ +
              |a4| * (|a1| * |a2| * ‖df3‖ + |a3| * (|a1| * ‖df2‖ + |a2| * ‖df1‖)) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
            calc _ ≤ ‖(a1 * a2) • df3‖ + ‖a3 • (a1 • df2 + a2 • df1)‖ := norm_add_le _ _
              _ = |a1| * |a2| * ‖df3‖ + |a3| * ‖a1 • df2 + a2 • df1‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
              _ ≤ |a1| * |a2| * ‖df3‖ + |a3| * (|a1| * ‖df2‖ + |a2| * ‖df1‖) := by
                  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
                  calc ‖a1 • df2 + a2 • df1‖
                      ≤ ‖a1 • df2‖ + ‖a2 • df1‖ := norm_add_le _ _
                    _ = |a1| * ‖df2‖ + |a2| * ‖df1‖ := by
                        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ht1 : |a1| * |a2| * |a3| * ‖df4‖ ≤
        (M_χ / κ_min) * (4 * K_E * C_v) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
      rw [ha2]
      calc |a1| * Real.exp (-F * E) * |a3| * ‖df4‖
          ≤ (M_χ / (κ_min * r ^ 2)) * Real.exp (-F * E) * (4 * K_E * (1 + E)) *
              (C_v * (1 + E) ^ 2 / r) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right ha1 (Real.exp_pos _).le)
              ha3 (abs_nonneg _) (by positivity)) hdf4 (norm_nonneg _) (by positivity)
        _ = (M_χ / κ_min) * (4 * K_E * C_v) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
            field_simp [hκmin.ne', hr_pos.ne']
    have ht2 : |a4| * (|a1| * |a2| * ‖df3‖) ≤
        (M_χ / κ_min) * (4 * K_E * C_v) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
      rw [ha2]
      calc |a4| * (|a1| * Real.exp (-F * E) * ‖df3‖)
          ≤ (4 * K_E * (1 + E)) * ((M_χ / (κ_min * r ^ 2)) * Real.exp (-F * E) *
              (C_v * (1 + E) ^ 2 / r)) :=
            mul_le_mul ha4 (mul_le_mul (mul_le_mul_of_nonneg_right ha1 (Real.exp_pos _).le)
              hdf3 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = (M_χ / κ_min) * (4 * K_E * C_v) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
            field_simp [hκmin.ne', hr_pos.ne']
    have ht3 : |a4| * (|a3| * (|a1| * ‖df2‖)) ≤
        (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
      calc |a4| * (|a3| * (|a1| * ‖df2‖))
          ≤ (4 * K_E * (1 + E)) * ((4 * K_E * (1 + E)) *
              ((M_χ / (κ_min * r ^ 2)) * (F * C_E * (1 + E) * Real.exp (-F * E) / r))) :=
            mul_le_mul ha4 (mul_le_mul ha3
              (mul_le_mul ha1 hdf2 (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) * (1 + E) ^ 3 *
              Real.exp (-F * E) / r ^ 3 := by
            field_simp [hκmin.ne', hr_pos.ne']; ring
    have ht4 : |a4| * (|a3| * (|a2| * ‖df1‖)) ≤
        C₁ * (16 * K_E ^ 2) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
      rw [ha2]
      have hsq3 : (1 + E) ^ 2 ≤ (1 + E) ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
      calc |a4| * (|a3| * (Real.exp (-F * E) * ‖df1‖))
          ≤ (4 * K_E * (1 + E)) * ((4 * K_E * (1 + E)) * (Real.exp (-F * E) * (C₁ / r ^ 3))) :=
            mul_le_mul ha4 (mul_le_mul ha3
              (mul_le_mul_of_nonneg_left hdf1 (Real.exp_pos _).le)
              (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = C₁ * (16 * K_E ^ 2) * (1 + E) ^ 2 * Real.exp (-F * E) / r ^ 3 := by ring
        _ ≤ C₁ * (16 * K_E ^ 2) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq3 (by positivity)) (Real.exp_pos _).le
    have hdist : |a4| * (|a1| * |a2| * ‖df3‖ + |a3| * (|a1| * ‖df2‖ + |a2| * ‖df1‖)) =
        |a4| * (|a1| * |a2| * ‖df3‖) + |a4| * (|a3| * (|a1| * ‖df2‖)) +
          |a4| * (|a3| * (|a2| * ‖df1‖)) := by ring
    have hrhs : (C₁ * (16 * K_E ^ 2) + (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) +
          2 * (M_χ / κ_min) * (4 * K_E * C_v)) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 =
        (M_χ / κ_min) * (4 * K_E * C_v) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 +
          (M_χ / κ_min) * (4 * K_E * C_v) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 +
          (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 +
          C₁ * (16 * K_E ^ 2) * (1 + E) ^ 3 * Real.exp (-F * E) / r ^ 3 := by ring
    linarith [htri, hdist, hrhs, ht1, ht2, ht3, ht4]
  have hinv_r3 : 1 / r ^ 3 ≤ K_E ^ 2 * (1 + E) ^ 2 / dnorm ^ 3 := by
    have hnorm_sq : dnorm ^ 2 = r ^ 2 * (1 + u ^ 2) := by
      rw [hdnorm_sq, hd0]; ring
    have hnorm_3 : dnorm ^ 3 ≤ r ^ 3 * (1 + u ^ 2) ^ 2 := by
      have h1 : dnorm = r * Real.sqrt (1 + u ^ 2) := by
        rw [← Real.sqrt_sq hdnorm_pos.le, hnorm_sq, Real.sqrt_mul (sq_nonneg r),
          Real.sqrt_sq hr_pos.le]
      rw [h1, mul_pow]
      have hs : Real.sqrt (1 + u ^ 2) ^ 3 ≤ (1 + u ^ 2) ^ 2 := by
        have hge1 : 1 ≤ Real.sqrt (1 + u ^ 2) := by
          have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + u ^ 2 by linarith [sq_nonneg u])
          rwa [Real.sqrt_one] at h
        have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
        have hcub : Real.sqrt (1 + u ^ 2) ^ 3 = (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) := by
          rw [pow_succ, hsq]
        have hle : Real.sqrt (1 + u ^ 2) ≤ 1 + u ^ 2 := by
          calc Real.sqrt (1 + u ^ 2)
              ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) :=
                le_mul_of_one_le_right (Real.sqrt_nonneg _) hge1
            _ = 1 + u ^ 2 := Real.mul_self_sqrt (by positivity)
        calc Real.sqrt (1 + u ^ 2) ^ 3
            = (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) := hcub
          _ ≤ (1 + u ^ 2) * (1 + u ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (1 + u ^ 2) ^ 2 := (sq _).symm
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have h1u2 : 1 + u ^ 2 ≤ K_E * (1 + E) := by linarith [hu2_le, hKE1]
    have hsq_u : (1 + u ^ 2) ^ 2 ≤ K_E ^ 2 * (1 + E) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1u2 2
      rwa [mul_pow] at this
    rw [div_le_div_iff₀ (pow_pos hr_pos 3) (pow_pos hdnorm_pos 3), one_mul]
    calc dnorm ^ 3 ≤ r ^ 3 * (1 + u ^ 2) ^ 2 := hnorm_3
      _ ≤ r ^ 3 * (K_E ^ 2 * (1 + E) ^ 2) := mul_le_mul_of_nonneg_left hsq_u (by positivity)
      _ = K_E ^ 2 * (1 + E) ^ 2 * r ^ 3 := by ring
  have hpow5 : (1 + E) ^ 5 ≤ 32 * (1 + E ^ 5) := by
    by_cases hE1 : E ≤ 1
    · have h1 : (1 + E) ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      norm_num at h1
      have : 0 ≤ E ^ 5 := pow_nonneg hE_nn 5
      linarith
    · push Not at hE1
      have h1 : (1 + E) ^ 5 ≤ (2 * E) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      rw [mul_pow] at h1
      norm_num at h1
      linarith
  have hE5 : (1 + E ^ 5) * Real.exp (-aE * E) ≤ 1 + (5 / aE) ^ 5 := by
    have h1e : Real.exp (-aE * E) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]; exact neg_nonpos.2 (mul_nonneg haE_pos.le hE_nn)
    have h5 := pow_le_exp_mul 5 haE_pos hE_nn
    have hinv : Real.exp (aE * E) * Real.exp (-aE * E) = 1 := by rw [← Real.exp_add]; simp
    have h2e : E ^ 5 * Real.exp (-aE * E) ≤ (5 / aE) ^ 5 := by
      calc E ^ 5 * Real.exp (-aE * E)
          ≤ ((5 / aE) ^ 5 * Real.exp (aE * E)) * Real.exp (-aE * E) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = (5 / aE) ^ 5 := by rw [mul_assoc, hinv, mul_one]
    linarith
  have hdecay : Real.exp (-aE * E) ≤
      Real.exp (F / (8 * κ_min)) * Real.exp (-(F / 4) * dnorm) := by
    have hnorm_rt : dnorm = Real.sqrt (d0 ^ 2 + r ^ 2) := by
      rw [← Real.sqrt_sq hdnorm_pos.le, hdnorm_sq]
    rw [hnorm_rt, haE_eq]
    simpa only [E] using exp_decay_split hF hκmin hκlo hr_pos hd0
  have hexp_eq : Real.exp (-F * E) = Real.exp (-aE * E) * Real.exp (-aE * E) := by
    rw [← Real.exp_add]; congr 1; rw [haE_eq]; ring
  set A_pre : ℝ := C₁ * (16 * K_E ^ 2) + (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) +
      2 * (M_χ / κ_min) * (4 * K_E * C_v)
  calc ‖(a1 * a2 * a3) • df4 + a4 • ((a1 * a2) • df3 + a3 • (a1 • df2 + a2 • df1))‖
      ≤ A_pre * (1 + E) ^ 3 * Real.exp (-F * E) * (1 / r ^ 3) := by
        rw [mul_one_div]; exact hleib
    _ ≤ A_pre * (1 + E) ^ 3 * Real.exp (-F * E) * (K_E ^ 2 * (1 + E) ^ 2 / dnorm ^ 3) :=
        mul_le_mul_of_nonneg_left hinv_r3 (by positivity)
    _ = A_pre * K_E ^ 2 * ((1 + E) ^ 5 * Real.exp (-aE * E)) * Real.exp (-aE * E) / dnorm ^ 3 := by
        rw [hexp_eq]; ring
    _ ≤ A_pre * K_E ^ 2 * (32 * (1 + (5 / aE) ^ 5)) *
          (Real.exp (F / (8 * κ_min)) * Real.exp (-(F / 4) * dnorm)) / dnorm ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hdnorm_pos.le 3)
        have h1 : (1 + E) ^ 5 * Real.exp (-aE * E) ≤ 32 * (1 + (5 / aE) ^ 5) := by
          calc (1 + E) ^ 5 * Real.exp (-aE * E)
              ≤ (32 * (1 + E ^ 5)) * Real.exp (-aE * E) :=
                mul_le_mul_of_nonneg_right hpow5 (Real.exp_pos _).le
            _ = 32 * ((1 + E ^ 5) * Real.exp (-aE * E)) := by ring
            _ ≤ 32 * (1 + (5 / aE) ^ 5) := mul_le_mul_of_nonneg_left hE5 (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hdecay
          (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (-(F / 4) * dnorm) / dnorm ^ 3 := by
        rw [hC_eq, hCpre_eq]; dsimp only [A_pre]; ring

private lemma isOpen_off_axis : IsOpen {y : E3 | y 1 ^ 2 + y 2 ^ 2 ≠ 0} :=
  isOpen_ne_fun (((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2).add
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.pow 2)) continuous_const

private lemma kernel_fderiv_f1_aux
    {F κ_min κ_max S M_χ M_χ' B_κ C₁ rsq r κ : ℝ} {χ : ℝ → ℝ} {κfn : E3 → ℝ}
    {drsq dκ : E3 →L[ℝ] ℝ} {Δ : E3}
    (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S) (hχ_cont : Continuous χ)
    (hMχ_eq : M_χ = Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1)
    (hMχ'_eq : M_χ' = (F * S ^ 2 / (2 * κ_min ^ 2)) * M_χ)
    (hBκ_nn : 0 ≤ B_κ)
    (hC1_eq : C₁ = (M_χ' * B_κ / κ_min) + (M_χ * B_κ / κ_min ^ 2) + (2 * M_χ / κ_min))
    (hr_pos : 0 < r) (hr_sq : r ^ 2 = rsq) (hκlo : κ_min ≤ κ) (hκhi : κ ≤ κ_max)
    (hκfn_eq : κfn Δ = κ) (hrsq_eq : Δ 1 ^ 2 + Δ 2 ^ 2 = rsq)
    (hdrsq : HasFDerivAt (fun y : E3 => y 1 ^ 2 + y 2 ^ 2) drsq Δ)
    (hnorm_drsq : ‖drsq‖ ≤ 2 * r)
    (hdκ : HasFDerivAt κfn dκ Δ) (hnorm_dκ : ‖dκ‖ ≤ B_κ / r) :
    ∃ df1 : E3 →L[ℝ] ℝ,
      HasFDerivAt (fun y : E3 => chiMoment F S χ (κfn y) / (κfn y * (y 1 ^ 2 + y 2 ^ 2))) df1 Δ ∧
      |chiMoment F S χ κ / (κ * rsq)| ≤ M_χ / (κ_min * r ^ 2) ∧
      ‖df1‖ ≤ C₁ / r ^ 3 := by
  have hκp : 0 < κ := lt_of_lt_of_le hκmin hκlo
  have hrsq_pos : 0 < rsq := by rw [← hr_sq]; exact sq_pos_of_pos hr_pos
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hMχ_nn : 0 ≤ M_χ := by rw [hMχ_eq]; positivity
  have hMχ'_nn : 0 ≤ M_χ' := by rw [hMχ'_eq]; positivity
  have hchi_bd := chiMoment_bounds hF hκmin hS hκlo hκhi hχ_cont
  have hchi_abs : |chiMoment F S χ κ| ≤ M_χ := by
    rw [abs_of_nonneg hchi_bd.1, hMχ_eq]; linarith [hchi_bd.2]
  set chiD : ℝ := ∫ lam in (-S)..S,
    χ lam ^ 2 * (-(F * lam ^ 2 / (2 * κ ^ 2))) * Real.exp (F * lam ^ 2 / (2 * κ))
  have hdchi : HasDerivAt (fun t : ℝ => chiMoment F S χ t) chiD κ :=
    hasDerivAt_chiMoment hF hS hκp hχ_cont
  have hdchi_κ : HasFDerivAt (fun y : E3 => chiMoment F S χ (κfn y)) (chiD • dκ) Δ := by
    rw [← hκfn_eq] at hdchi
    exact hdchi.comp_hasFDerivAt Δ hdκ
  have hchiD_abs : |chiD| ≤ M_χ' := by
    rw [hMχ'_eq, hMχ_eq]
    exact abs_chiMomentDeriv_le hF hκmin hS hκlo hκhi hχ_cont
  set df1 : E3 →L[ℝ] ℝ :=
    (1 / (κ * rsq) ^ 2) •
      ((κ * rsq) • (chiD • dκ) - chiMoment F S χ κ • (κ • drsq + rsq • dκ))
  refine ⟨df1, ?_, ?_, ?_⟩
  · have hmul : HasFDerivAt (fun y : E3 => κfn y * (y 1 ^ 2 + y 2 ^ 2))
        (κ • drsq + rsq • dκ) Δ := by
      have h := hdκ.mul hdrsq
      rwa [hκfn_eq, hrsq_eq] at h
    have h := hasFDerivAt_div_real hdchi_κ hmul
      (by rw [hκfn_eq, hrsq_eq]; exact mul_ne_zero hκp.ne' hrsq_pos.ne')
    rwa [hκfn_eq, hrsq_eq] at h
  · rw [abs_div, abs_of_pos (mul_pos hκp hrsq_pos), ← hr_sq]
    exact div_le_div₀ hMχ_nn hchi_abs (by positivity)
      (mul_le_mul_of_nonneg_right hκlo (sq_nonneg r))
  · dsimp only [df1]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    have hnum : ‖(κ * rsq) • (chiD • dκ) -
        chiMoment F S χ κ • (κ • drsq + rsq • dκ)‖ ≤
        (M_χ' * B_κ * κ + M_χ * B_κ + 2 * M_χ * κ) * r := by
      calc _ ≤ ‖(κ * rsq) • (chiD • dκ)‖ + ‖chiMoment F S χ κ • (κ • drsq + rsq • dκ)‖ :=
            norm_sub_le _ _
        _ ≤ ‖(κ * rsq) • (chiD • dκ)‖ +
              (‖chiMoment F S χ κ • (κ • drsq)‖ + ‖chiMoment F S χ κ • (rsq • dκ)‖) := by
            have hsm : chiMoment F S χ κ • (κ • drsq + rsq • dκ) =
                chiMoment F S χ κ • (κ • drsq) + chiMoment F S χ κ • (rsq • dκ) :=
              smul_add _ _ _
            rw [hsm]
            exact add_le_add le_rfl (norm_add_le _ _)
        _ = ‖(κ * rsq) • (chiD • dκ)‖ + ‖chiMoment F S χ κ • (κ • drsq)‖ +
              ‖chiMoment F S χ κ • (rsq • dκ)‖ := (add_assoc _ _ _).symm
        _ = (κ * rsq) * (|chiD| * ‖dκ‖) + |chiMoment F S χ κ| * (κ * ‖drsq‖) +
              |chiMoment F S χ κ| * (rsq * ‖dκ‖) := by
            simp only [norm_smul, Real.norm_of_nonneg (mul_nonneg hκp.le hrsq_pos.le),
              Real.norm_of_nonneg hκp.le, Real.norm_of_nonneg hrsq_pos.le, Real.norm_eq_abs]
        _ ≤ (κ * r ^ 2) * (M_χ' * (B_κ / r)) + M_χ * (κ * (2 * r)) +
              M_χ * (r ^ 2 * (B_κ / r)) := by
            rw [← hr_sq]
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left
                (mul_le_mul hchiD_abs hnorm_dκ (norm_nonneg _) hMχ'_nn) (by positivity)
            · exact mul_le_mul hchi_abs (mul_le_mul_of_nonneg_left hnorm_drsq hκp.le)
                (by positivity) hMχ_nn
            · exact mul_le_mul hchi_abs (mul_le_mul_of_nonneg_left hnorm_dκ (sq_nonneg r))
                (by positivity) hMχ_nn
        _ = (M_χ' * B_κ * κ + M_χ * B_κ + 2 * M_χ * κ) * r := by
            field_simp [hr_pos.ne']; ring
    calc _ ≤ ((M_χ' * B_κ * κ + M_χ * B_κ + 2 * M_χ * κ) * r) / (κ * rsq) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = ((M_χ' * B_κ * κ + M_χ * B_κ + 2 * M_χ * κ) * r) / (κ * r ^ 2) ^ 2 := by rw [← hr_sq]
      _ = (M_χ' * B_κ / κ + M_χ * B_κ / κ ^ 2 + 2 * M_χ / κ) / r ^ 3 := by
          field_simp [hκp.ne', hr_pos.ne']
      _ ≤ C₁ / r ^ 3 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [hC1_eq]
          have h1 := div_le_div_of_nonneg_left (mul_nonneg hMχ'_nn hBκ_nn) hκmin hκlo
          have h2 := div_le_div_of_nonneg_left (mul_nonneg hMχ_nn hBκ_nn)
            (sq_pos_of_pos hκmin) (pow_le_pow_left₀ hκmin.le hκlo 2)
          have h3 := div_le_div_of_nonneg_left (mul_nonneg zero_le_two hMχ_nn) hκmin hκlo
          linarith

/-- **Uniform exponential-singular kernel gradient decay**: for EVERY `Δ ≠ 0` (including the
punctured axis `Δ₁ = Δ₂ = 0, Δ₀ ≠ 0`) and all anisotropic strictly convex bends
`κ_min ≤ κ(ω) ≤ κ_max`,
`‖fderiv ℝ (frozenNormalKernel F a₁ a₂ b S χ i j) Δ‖ ≤ C * exp(-(F / 4) * ‖Δ‖) / ‖Δ‖³`. -/
theorem norm_fderiv_frozenNormalKernel_le
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ (i j : Fin 6) (Δ : E3), Δ ≠ 0 →
        ‖fderiv ℝ (frozenNormalKernel F a₁ a₂ b S χ i j) Δ‖ ≤
          C * Real.exp (-(F / 4) * ‖Δ‖) / ‖Δ‖ ^ 3 := by
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  set M_χ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1
  set M_χ' : ℝ := (F * S ^ 2 / (2 * κ_min ^ 2)) * M_χ
  set B_κ : ℝ := 16 * κ_max
  set C₁ : ℝ := (M_χ' * B_κ / κ_min) + (M_χ * B_κ / κ_min ^ 2) + (2 * M_χ / κ_min)
  set K_E : ℝ := 1 + 2 * κ_max + 2 / κ_min
  set C_E : ℝ := (2 / κ_min + B_κ / (2 * κ_min ^ 2) + B_κ / 2 + κ_max) * K_E
  set C_v : ℝ := 4 * (2 + κ_max) * (2 + B_κ + κ_max) * K_E ^ 2 + 16 * (1 + κ_max) * K_E
  set aE : ℝ := F / 2
  have haE_pos : 0 < aE := by positivity
  set C_pre : ℝ := (C₁ * (16 * K_E ^ 2) + (M_χ / κ_min) * (F * C_E) * (16 * K_E ^ 2) +
      2 * (M_χ / κ_min) * (4 * K_E * C_v)) * (32 * K_E ^ 2)
  set C : ℝ := C_pre * (1 + (5 / aE) ^ 5) * Real.exp (F / (8 * κ_min))
  refine ⟨C, by positivity, fun a₁ a₂ b hbend i j Δ hΔ => ?_⟩
  by_cases haxis : Δ 1 ^ 2 + Δ 2 ^ 2 = 0
  · have hfd := (hasFDerivAt_frozenNormalKernel_axis hF hκmin hS hbend hχ_cont i j hΔ haxis).fderiv
    rw [hfd, norm_zero]
    positivity
  · obtain ⟨ha1, ha2, hb⟩ := bend_coeff_bounds_local
      (fun θ => ⟨le_trans hκmin.le (hbend θ).1, (hbend θ).2⟩)
    set rsq : ℝ := Δ 1 ^ 2 + Δ 2 ^ 2
    have hrsq_pos : 0 < rsq := lt_of_le_of_ne (by positivity) (Ne.symm haxis)
    set r : ℝ := Real.sqrt rsq
    have hr_pos : 0 < r := Real.sqrt_pos.2 hrsq_pos
    have hr_sq : r ^ 2 = rsq := Real.sq_sqrt hrsq_pos.le
    set w₁ : ℝ := Δ 1 / r
    set w₂ : ℝ := Δ 2 / r
    have hw_sq : w₁ ^ 2 + w₂ ^ 2 = 1 := by
      dsimp only [w₁, w₂]; rw [div_pow, div_pow, ← add_div, hr_sq]; exact div_self haxis
    obtain ⟨hw1, hw2⟩ := abs_le_one_of_sq_add_sq_eq_one hw_sq
    set κ : ℝ := bendForm a₁ a₂ b w₁ w₂
    have hκ := bendForm_unit_bounds hbend hw_sq
    have hκp : 0 < κ := lt_of_lt_of_le hκmin hκ.1
    set u : ℝ := Δ 0 / r
    set E : ℝ := u ^ 2 / (2 * κ) + κ * rsq / 2
    have hE_nn : 0 ≤ E := by positivity
    have hKE1 : 1 ≤ K_E := by
      dsimp only [K_E]; linarith [show 0 ≤ 2 * κ_max + 2 / κ_min by positivity]
    -- Coordinate projections & Fréchet derivatives on `{y | y₁² + y₂² ≠ 0}`
    let p0 : E3 →L[ℝ] ℝ := coordCLM 0
    let p1 : E3 →L[ℝ] ℝ := coordCLM 1
    let p2 : E3 →L[ℝ] ℝ := coordCLM 2
    have hp0 : HasFDerivAt (fun y : E3 => y 0) p0 Δ := hasFDerivAt_coord 0 Δ
    have hp1 : HasFDerivAt (fun y : E3 => y 1) p1 Δ := hasFDerivAt_coord 1 Δ
    have hp2 : HasFDerivAt (fun y : E3 => y 2) p2 Δ := hasFDerivAt_coord 2 Δ
    let drsq : E3 →L[ℝ] ℝ := (2 * Δ 1) • p1 + (2 * Δ 2) • p2
    have hdrsq : HasFDerivAt (fun y : E3 => y 1 ^ 2 + y 2 ^ 2) drsq Δ :=
      (hasFDerivAt_sq_real hp1).add (hasFDerivAt_sq_real hp2)
    have hnorm_drsq : ‖drsq‖ ≤ 2 * r := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [drsq, add_apply, smul_apply,
        smul_eq_mul, p1, p2, coordCLM_apply, Real.norm_eq_abs]
      have hcs : (2 * Δ 1 * v 1 + 2 * Δ 2 * v 2) ^ 2 ≤ (2 * r * ‖v‖) ^ 2 := by
        have hv : v 1 ^ 2 + v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [norm_sq_E3]; nlinarith [sq_nonneg (v 0)]
        have h1 : (Δ 1 * v 1 + Δ 2 * v 2) ^ 2 ≤ (Δ 1 ^ 2 + Δ 2 ^ 2) * (v 1 ^ 2 + v 2 ^ 2) := by
          nlinarith [sq_nonneg (Δ 1 * v 2 - Δ 2 * v 1)]
        rw [mul_pow, mul_pow, hr_sq]
        nlinarith [hrsq_pos]
      exact abs_le_of_sq_le_sq (by positivity) hcs
    let dr : E3 →L[ℝ] ℝ := (1 / (2 * r)) • drsq
    have hdr : HasFDerivAt (fun y : E3 => Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) dr Δ :=
      hasFDerivAt_sqrt_real hdrsq hrsq_pos.ne'
    have hnorm_dr : ‖dr‖ ≤ 1 := by
      dsimp only [dr]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 1 / (2 * r) * ‖drsq‖ ≤ 1 / (2 * r) * (2 * r) :=
            mul_le_mul_of_nonneg_left hnorm_drsq (by positivity)
        _ = 1 := by field_simp [hr_pos.ne']
    let dw1 : E3 →L[ℝ] ℝ := (1 / r ^ 2) • (r • p1 - (Δ 1) • dr)
    have hdw1 : HasFDerivAt (fun y : E3 => y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) dw1 Δ :=
      hasFDerivAt_div_real hp1 hdr hr_pos.ne'
    have hnorm_dw1 : ‖dw1‖ ≤ 2 / r := by
      dsimp only [dw1]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖r • p1 - (Δ 1) • dr‖ ≤ r + |Δ 1| := by
        calc ‖r • p1 - (Δ 1) • dr‖
            ≤ ‖r • p1‖ + ‖(Δ 1) • dr‖ := norm_sub_le _ _
          _ = r * ‖p1‖ + |Δ 1| * ‖dr‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_pos.le, Real.norm_eq_abs]
          _ ≤ r * 1 + |Δ 1| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (norm_proj_E3 1) hr_pos.le)
              (mul_le_mul_of_nonneg_left hnorm_dr (abs_nonneg _))
          _ = r + |Δ 1| := by ring
      have hd1 : |Δ 1| ≤ r :=
        abs_le_of_sq_le_sq hr_pos.le (by rw [hr_sq]; linarith [sq_nonneg (Δ 2)])
      calc 1 / r ^ 2 * ‖r • p1 - (Δ 1) • dr‖ ≤ 1 / r ^ 2 * (2 * r) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 / r := by field_simp [hr_pos.ne']
    let dw2 : E3 →L[ℝ] ℝ := (1 / r ^ 2) • (r • p2 - (Δ 2) • dr)
    have hdw2 : HasFDerivAt (fun y : E3 => y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) dw2 Δ :=
      hasFDerivAt_div_real hp2 hdr hr_pos.ne'
    have hnorm_dw2 : ‖dw2‖ ≤ 2 / r := by
      dsimp only [dw2]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖r • p2 - (Δ 2) • dr‖ ≤ r + |Δ 2| := by
        calc ‖r • p2 - (Δ 2) • dr‖
            ≤ ‖r • p2‖ + ‖(Δ 2) • dr‖ := norm_sub_le _ _
          _ = r * ‖p2‖ + |Δ 2| * ‖dr‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_pos.le, Real.norm_eq_abs]
          _ ≤ r * 1 + |Δ 2| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (norm_proj_E3 2) hr_pos.le)
              (mul_le_mul_of_nonneg_left hnorm_dr (abs_nonneg _))
          _ = r + |Δ 2| := by ring
      have hd2 : |Δ 2| ≤ r :=
        abs_le_of_sq_le_sq hr_pos.le (by rw [hr_sq]; linarith [sq_nonneg (Δ 1)])
      calc 1 / r ^ 2 * ‖r • p2 - (Δ 2) • dr‖ ≤ 1 / r ^ 2 * (2 * r) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 / r := by field_simp [hr_pos.ne']
    let du : E3 →L[ℝ] ℝ := (1 / r ^ 2) • (r • p0 - (Δ 0) • dr)
    have hdu : HasFDerivAt (fun y : E3 => y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) du Δ :=
      hasFDerivAt_div_real hp0 hdr hr_pos.ne'
    have hnorm_du : ‖du‖ ≤ (1 + |u|) / r := by
      dsimp only [du]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖r • p0 - (Δ 0) • dr‖ ≤ r + |Δ 0| := by
        calc ‖r • p0 - (Δ 0) • dr‖
            ≤ ‖r • p0‖ + ‖(Δ 0) • dr‖ := norm_sub_le _ _
          _ = r * ‖p0‖ + |Δ 0| * ‖dr‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_pos.le, Real.norm_eq_abs]
          _ ≤ r * 1 + |Δ 0| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (norm_proj_E3 0) hr_pos.le)
              (mul_le_mul_of_nonneg_left hnorm_dr (abs_nonneg _))
          _ = r + |Δ 0| := by ring
      have hd0 : |Δ 0| = |u| * r := by
        dsimp only [u]; rw [abs_div, abs_of_pos hr_pos, div_mul_cancel₀ _ hr_pos.ne']
      calc 1 / r ^ 2 * ‖r • p0 - (Δ 0) • dr‖ ≤ 1 / r ^ 2 * (r + |u| * r) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 + |u|) / r := by field_simp [hr_pos.ne']
    -- `κ(y)` and its derivative
    let κfn : E3 → ℝ := fun y =>
      bendForm a₁ a₂ b (y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2))
        (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2))
    let dκ : E3 →L[ℝ] ℝ :=
      (2 * a₁ * w₁) • dw1 + (2 * b) • (w₁ • dw2 + w₂ • dw1) + (2 * a₂ * w₂) • dw2
    have hdκ : HasFDerivAt κfn dκ Δ := by
      have ht1 : HasFDerivAt (fun y : E3 => a₁ * (y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) ^ 2)
          ((2 * a₁ * w₁) • dw1) Δ := by
        have h := (hasFDerivAt_sq_real hdw1).const_mul a₁
        have heq : (2 * a₁ * w₁) • dw1 = a₁ • ((2 * w₁) • dw1) := by
          ext v; simp; ring
        rwa [heq]
      have ht2 : HasFDerivAt (fun y : E3 =>
          2 * b * (y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) * (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)))
          ((2 * b) • (w₁ • dw2 + w₂ • dw1)) Δ := by
        have hfn : (fun y : E3 =>
            2 * b * (y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) * (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2))) =
            fun y => (2 * b) *
              ((y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) * (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2))) := by
          funext y; ring
        rw [hfn]
        exact (hdw1.mul hdw2).const_mul (2 * b)
      have ht3 : HasFDerivAt (fun y : E3 => a₂ * (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) ^ 2)
          ((2 * a₂ * w₂) • dw2) Δ := by
        have h := (hasFDerivAt_sq_real hdw2).const_mul a₂
        have heq : (2 * a₂ * w₂) • dw2 = a₂ • ((2 * w₂) • dw2) := by
          ext v; simp; ring
        rwa [heq]
      exact (ht1.add ht2).add ht3
    have hnorm_dκ : ‖dκ‖ ≤ B_κ / r := by
      have h1 : ‖(2 * a₁ * w₁) • dw1‖ ≤ 4 * κ_max / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        have : 2 * |a₁| * |w₁| ≤ 2 * κ_max := by nlinarith [abs_nonneg a₁, abs_nonneg w₁]
        calc 2 * |a₁| * |w₁| * ‖dw1‖ ≤ (2 * κ_max) * (2 / r) :=
              mul_le_mul this hnorm_dw1 (norm_nonneg _) (by positivity)
          _ = 4 * κ_max / r := by ring
      have h2 : ‖(2 * b) • (w₁ • dw2 + w₂ • dw1)‖ ≤ 8 * κ_max / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        have hm : ‖w₁ • dw2 + w₂ • dw1‖ ≤ 4 / r := by
          calc ‖w₁ • dw2 + w₂ • dw1‖
              ≤ ‖w₁ • dw2‖ + ‖w₂ • dw1‖ := norm_add_le _ _
            _ = |w₁| * ‖dw2‖ + |w₂| * ‖dw1‖ := by
                simp only [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * (2 / r) + 1 * (2 / r) :=
                add_le_add (mul_le_mul hw1 hnorm_dw2 (norm_nonneg _) zero_le_one)
                  (mul_le_mul hw2 hnorm_dw1 (norm_nonneg _) zero_le_one)
            _ = 4 / r := by ring
        calc 2 * |b| * ‖w₁ • dw2 + w₂ • dw1‖ ≤ (2 * κ_max) * (4 / r) :=
              mul_le_mul (by linarith) hm (norm_nonneg _) (by positivity)
          _ = 8 * κ_max / r := by ring
      have h3 : ‖(2 * a₂ * w₂) • dw2‖ ≤ 4 * κ_max / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
        have : 2 * |a₂| * |w₂| ≤ 2 * κ_max := by nlinarith [abs_nonneg a₂, abs_nonneg w₂]
        calc 2 * |a₂| * |w₂| * ‖dw2‖ ≤ (2 * κ_max) * (2 / r) :=
              mul_le_mul this hnorm_dw2 (norm_nonneg _) (by positivity)
          _ = 4 * κ_max / r := by ring
      dsimp only [dκ, B_κ]
      calc ‖(2 * a₁ * w₁) • dw1 + (2 * b) • (w₁ • dw2 + w₂ • dw1) + (2 * a₂ * w₂) • dw2‖
          ≤ ‖(2 * a₁ * w₁) • dw1‖ + ‖(2 * b) • (w₁ • dw2 + w₂ • dw1)‖ +
              ‖(2 * a₂ * w₂) • dw2‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 4 * κ_max / r + 8 * κ_max / r + 4 * κ_max / r := by linarith
        _ = 16 * κ_max / r := by ring
    -- `f₁(y) = chiMoment(κ(y)) / (κ(y) * rsq(y))` via helper
    let f1 : E3 → ℝ := fun y => chiMoment F S χ (κfn y) / (κfn y * (y 1 ^ 2 + y 2 ^ 2))
    obtain ⟨df1, hdf1, hf1_abs, hnorm_df1⟩ :=
      kernel_fderiv_f1_aux hF hκmin hS hχ_cont rfl rfl (by dsimp only [B_κ]; positivity) rfl
        hr_pos hr_sq hκ.1 hκ.2 rfl rfl hdrsq hnorm_drsq hdκ hnorm_dκ
    -- `E(y)` and `f₂(y) = exp(-F * E(y))`, plus tensor factors `f₃`, `f₄` via helpers
    let Efn : E3 → ℝ := fun y =>
      (y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) ^ 2 / (2 * κfn y) +
        κfn y * (y 1 ^ 2 + y 2 ^ 2) / 2
    let f2 : E3 → ℝ := fun y => Real.exp (-F * Efn y)
    obtain ⟨hu2_le, hr2_le, hu_le, hr_le, df2, hdf2, hnorm_df2⟩ :=
      kernel_fderiv_f2_aux hF hκmin hκmax (by dsimp only [B_κ]; positivity) rfl rfl
        hr_pos hr_sq hκ.1 hκ.2 rfl rfl rfl hdrsq hnorm_drsq hdκ hnorm_dκ hdu hnorm_du
    obtain ⟨df3, hdf3, hf3_abs, hnorm_df3⟩ :=
      kernel_fderiv_vec_aux hκmin hκmax (by dsimp only [B_κ]; positivity) rfl rfl
        hr_pos hr_sq hκ.1 hκ.2 hw1 hw2 rfl rfl rfl rfl rfl hdr hnorm_dr hdw1 hnorm_dw1
        hdw2 hnorm_dw2 hdκ hnorm_dκ hdu hnorm_du hu2_le hu_le hr_le (by norm_num : |(-1 : ℝ)| = 1) i
    obtain ⟨df4, hdf4, hf4_abs, hnorm_df4⟩ :=
      kernel_fderiv_vec_aux hκmin hκmax (by dsimp only [B_κ]; positivity) rfl rfl
        hr_pos hr_sq hκ.1 hκ.2 hw1 hw2 rfl rfl rfl rfl rfl hdr hnorm_dr hdw1 hnorm_dw1
        hdw2 hnorm_dw2 hdκ hnorm_dκ hdu hnorm_du hu2_le hu_le hr_le (by norm_num : |(1 : ℝ)| = 1) j
    let f3 : E3 → ℝ := fun y =>
      kernelTensorVec (y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2) +
        (-1) * κfn y * Real.sqrt (y 1 ^ 2 + y 2 ^ 2))
        (y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) i
    let f4 : E3 → ℝ := fun y =>
      kernelTensorVec (y 0 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2) +
        1 * κfn y * Real.sqrt (y 1 ^ 2 + y 2 ^ 2))
        (y 1 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) (y 2 / Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) j
    have hprod_fderiv := ((hdf1.mul hdf2).mul hdf3).mul hdf4
    have heq_nhds : frozenNormalKernel F a₁ a₂ b S χ i j =ᶠ[𝓝 Δ]
        fun y => f1 y * f2 y * f3 y * f4 y := by
      filter_upwards [isOpen_off_axis.mem_nhds haxis] with y hy
      unfold frozenNormalKernel
      simp only [hy, ↓reduceIte, f1, f2, f3, f4, Efn, κfn]
      congr 2 <;> ring_nf
    have hfd_K := hprod_fderiv.congr_of_eventuallyEq heq_nhds
    rw [hfd_K.fderiv]
    -- Leibniz norm bound via extracted helper
    have hnorm_pos : 0 < ‖Δ‖ := norm_pos_iff.2 hΔ
    have hnorm_sq_d : ‖Δ‖ ^ 2 = Δ 0 ^ 2 + r ^ 2 := by
      rw [norm_sq_E3, hr_sq]; dsimp only [rsq]; ring
    have hd0 : Δ 0 = u * r := by dsimp only [u]; field_simp [hr_pos.ne']
    have hKE1 : 1 ≤ K_E := by
      dsimp only [K_E]; linarith [show 0 ≤ 2 * κ_max + 2 / κ_min by positivity]
    have hMχ_nn : 0 ≤ M_χ := by dsimp only [M_χ]; positivity
    have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁, M_χ', B_κ]; positivity
    have hCE_nn : 0 ≤ C_E := by dsimp only [C_E, B_κ, K_E]; positivity
    have hCv_nn : 0 ≤ C_v := by dsimp only [C_v, B_κ, K_E]; positivity
    have hf2_eq : |f2 Δ| = Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) := by
      dsimp only [f2, Efn, κfn, u]; rw [hr_sq]; exact abs_of_pos (Real.exp_pos _)
    have hf3_abs' : |f3 Δ| ≤ 4 * K_E * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) := by
      simpa only [f3, κfn, ← hr_sq] using hf3_abs
    have hf4_abs' : |f4 Δ| ≤ 4 * K_E * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) := by
      simpa only [f4, κfn, ← hr_sq] using hf4_abs
    have hdf2' : ‖df2‖ ≤ F * C_E * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
        Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) / r := by
      simpa only [← hr_sq] using hnorm_df2
    have hdf3' : ‖df3‖ ≤ C_v * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ^ 2 / r := by
      simpa only [← hr_sq] using hnorm_df3
    have hdf4' : ‖df4‖ ≤ C_v * (1 + (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ^ 2 / r := by
      simpa only [← hr_sq] using hnorm_df4
    have hu2_le' : u ^ 2 ≤ K_E * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2) := by
      simpa only [← hr_sq] using hu2_le
    exact kernel_fderiv_leibniz_tail hF hκmin hMχ_nn hC1_nn hKE1 hCE_nn hCv_nn rfl rfl rfl
      hκ.1 hr_pos hd0 hnorm_pos hnorm_sq_d hf1_abs hf2_eq hf3_abs' hf4_abs'
      hnorm_df1 hdf2' hdf3' hdf4' hu2_le'

/-- Measure-preserving measurable equivalence `E3 ≃ᵐ ℝ × (ℝ × ℝ)` mapping
`Δ ↦ (Δ 0, (Δ 1, Δ 2))`. -/
noncomputable def e3ToProd : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans <|
      (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))

lemma e3ToProd_apply (Δ : E3) : e3ToProd Δ = (Δ 0, (Δ 1, Δ 2)) := rfl

lemma e3ToProd_symm_apply (d₀ : ℝ) (p : ℝ × ℝ) :
    e3ToProd.symm (d₀, p) 0 = d₀ ∧
      e3ToProd.symm (d₀, p) 1 = p.1 ∧
      e3ToProd.symm (d₀, p) 2 = p.2 := by
  have h := e3ToProd.apply_symm_apply (d₀, p)
  rw [e3ToProd_apply] at h
  exact ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h, congrArg (Prod.snd ∘ Prod.snd) h⟩

lemma volume_preserving_e3ToProd : MeasurePreserving e3ToProd volume volume := by
  unfold e3ToProd
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)

/-- `frozenNormalKernel` is (Borel) measurable: continuous off the axis `Δ_⊥ = 0`, `0` on it.
(Strengthened from the former private a.e.-strong form, for the Schur kernels of W3c-4.) -/
lemma frozenNormalKernel_measurable {F κ_min a₁ a₂ b S : ℝ}
    (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) :
    Measurable (frozenNormalKernel F a₁ a₂ b S χ i j) := by
  have hopen : IsOpen {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} :=
    isOpen_ne_fun (by fun_prop : Continuous fun Δ : E3 => Δ 1 ^ 2 + Δ 2 ^ 2) continuous_const
  have hcont_on : ContinuousOn (frozenNormalKernel F a₁ a₂ b S χ i j)
      {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} := by
    have hr_c : ContinuousOn (fun Δ : E3 => Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} := by fun_prop
    have hr_ne : ∀ Δ ∈ {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0},
        Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) ≠ 0 := fun Δ hΔ =>
      (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hΔ))).ne'
    have hw1_c : ContinuousOn (fun Δ : E3 => Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} :=
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.continuousOn).div hr_c hr_ne
    have hw2_c : ContinuousOn (fun Δ : E3 => Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousOn).div hr_c hr_ne
    have hu_c : ContinuousOn (fun Δ : E3 => Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} :=
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.continuousOn).div hr_c hr_ne
    have hκ_c : ContinuousOn (fun Δ : E3 => bendForm a₁ a₂ b
        (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)))
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} := by
      unfold bendForm
      exact (((continuousOn_const.mul (hw1_c.pow 2)).add
        ((continuousOn_const.mul hw1_c).mul hw2_c)).add (continuousOn_const.mul (hw2_c.pow 2)))
    have hκ_pos : ∀ Δ ∈ {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0},
        0 < bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
          (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) := by
      intro Δ hΔ
      have hrsq : 0 < Δ 1 ^ 2 + Δ 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hΔ)
      have hw : (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) ^ 2 +
          (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hrsq.le]; exact div_self hΔ
      set ζ : ℂ := ⟨Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2), Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)⟩
      have hζ : ‖ζ‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [ζ]
        rw [show (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) +
          (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) = 1 by
            nlinarith [hw], Real.sqrt_one]
      have hζ_ne : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; norm_num at hζ
      have hc : Real.cos (Complex.arg ζ) = Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) := by
        have := Complex.cos_arg hζ_ne; rw [hζ, div_one] at this; exact this
      have hs : Real.sin (Complex.arg ζ) = Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) := by
        have := Complex.sin_arg ζ; rw [hζ, div_one] at this; exact this
      rw [← hc, ← hs]
      exact lt_of_lt_of_le hκmin (hbend (Complex.arg ζ))
    have hchi_c : ContinuousOn (fun κ : ℝ => chiMoment F S χ κ) (Set.Ioi 0) := by
      intro κ hκ
      have h2ne : ∀ p : Set.Ioi (0 : ℝ) × ℝ, 2 * (p.1 : ℝ) ≠ 0 := fun p =>
        mul_ne_zero two_ne_zero p.1.2.ne'
      have hjoint : Continuous (Function.uncurry fun (p : Set.Ioi (0 : ℝ)) (lam : ℝ) =>
          χ lam ^ 2 * Real.exp (F * lam ^ 2 / (2 * (p : ℝ)))) :=
        ((hχ_cont.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_snd.pow 2)).div
            (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) h2ne))
      have hcont_sub : Continuous (fun p : Set.Ioi (0 : ℝ) => chiMoment F S χ (p : ℝ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (μ := (volume : Measure ℝ)) hjoint (-S) S
      exact (continuousOn_iff_continuous_domRestrict.2 hcont_sub) κ hκ
    have hchi_comp : ContinuousOn (fun Δ : E3 => chiMoment F S χ
        (bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
          (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))))
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} :=
      hchi_c.comp hκ_c fun Δ hΔ => hκ_pos Δ hΔ
    have hvec_c : ∀ (vfn : E3 → ℝ) (hv : ContinuousOn vfn {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0})
        (k : Fin 6), ContinuousOn (fun Δ : E3 => kernelTensorVec (vfn Δ)
          (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) k)
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} := by
      intro vfn hv k
      fin_cases k <;> unfold kernelTensorVec <;> dsimp only
      · exact hv.pow 2
      · exact hw1_c.pow 2
      · exact hw2_c.pow 2
      · exact continuousOn_const.mul (hv.mul hw1_c)
      · exact continuousOn_const.mul (hv.mul hw2_c)
      · exact continuousOn_const.mul (hw1_c.mul hw2_c)
    have hmain_c : ContinuousOn (fun Δ : E3 =>
        (chiMoment F S χ (bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
          (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))) /
          (bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
            (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * (Δ 1 ^ 2 + Δ 2 ^ 2))) *
        Real.exp (-F * ((Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) ^ 2 /
          (2 * bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
            (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))) +
          bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
            (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * (Δ 1 ^ 2 + Δ 2 ^ 2) / 2)) *
        kernelTensorVec (Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) -
          bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
            (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
          (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) i *
        kernelTensorVec (Δ 0 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) +
          bendForm a₁ a₂ b (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
            (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) * Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2))
          (Δ 1 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) (Δ 2 / Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) j)
        {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} := by
      have hrsq_c : ContinuousOn (fun Δ : E3 => Δ 1 ^ 2 + Δ 2 ^ 2)
          {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} := by fun_prop
      refine (((hchi_comp.div (hκ_c.mul hrsq_c) fun Δ hΔ =>
        mul_ne_zero (hκ_pos Δ hΔ).ne' hΔ).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (((hu_c.pow 2).div (continuousOn_const.mul hκ_c) fun Δ hΔ =>
            mul_ne_zero two_ne_zero (hκ_pos Δ hΔ).ne').add
            ((hκ_c.mul hrsq_c).div_const 2))))).mul
        (hvec_c _ (hu_c.sub (hκ_c.mul hr_c)) i)).mul (hvec_c _ (hu_c.add (hκ_c.mul hr_c)) j)
    refine hmain_c.congr fun Δ hΔ => ?_
    unfold frozenNormalKernel
    exact ite_eq_right_iff.2 fun h0 => absurd h0 hΔ
  have hfn_eq : frozenNormalKernel F a₁ a₂ b S χ i j =
      Set.indicator {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} (frozenNormalKernel F a₁ a₂ b S χ i j) := by
    ext Δ; by_cases h : Δ 1 ^ 2 + Δ 2 ^ 2 = 0
    · simp [frozenNormalKernel, h]
    · exact (Set.indicator_of_mem (show Δ ∈ {Δ : E3 | Δ 1 ^ 2 + Δ 2 ^ 2 ≠ 0} from h) _).symm
  classical
  rw [hfn_eq, ← Set.piecewise_eq_indicator]
  exact hcont_on.measurable_piecewise continuousOn_const hopen.measurableSet

private lemma aestronglyMeasurable_frozenNormalKernel {F κ_min a₁ a₂ b S : ℝ}
    (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) :
    AEStronglyMeasurable (frozenNormalKernel F a₁ a₂ b S χ i j) volume :=
  (frozenNormalKernel_measurable hκmin hbend hχ_cont i j).aestronglyMeasurable

/-- **`L¹(ℝ³)` integrability of `frozenNormalKernel`**: `K_{ij} ∈ L¹(ℝ³)` for every `(i, j)`. -/
theorem integrable_frozenNormalKernel
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) :
    Integrable (frozenNormalKernel F a₁ a₂ b S χ i j) := by
  have hκle : κ_min ≤ κ_max := (hbend 0).1.trans (hbend 0).2
  obtain ⟨C, hC, hbd⟩ := abs_frozenNormalKernel_le hF hκmin hκle hS hχ_cont
  have hmeas : AEStronglyMeasurable (frozenNormalKernel F a₁ a₂ b S χ i j) volume :=
    aestronglyMeasurable_frozenNormalKernel hκmin (fun θ => (hbend θ).1) hχ_cont i j
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  -- Bound via `e3ToProd` + Fubini (`lintegral_prod_symm`) + `lintegral_comp_polarCoord_symm`
  set g : ℝ × (ℝ × ℝ) → ENNReal := fun q =>
    ENNReal.ofReal (C * Real.exp (-(F / 4) * Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)) /
      (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))
  have hg_meas : Measurable g := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        C * Real.exp (-(F / 4) * Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2))) := by fun_prop
    exact this.measurable.div (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) =>
      q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2).measurable
  have hdom : ∫⁻ Δ : E3, ENNReal.ofReal ‖frozenNormalKernel F a₁ a₂ b S χ i j Δ‖ ≤
      ∫⁻ q : ℝ × (ℝ × ℝ), g q := by
    rw [← volume_preserving_e3ToProd.lintegral_comp_emb e3ToProd.measurableEmbedding]
    have hzero : volume ({(0 : E3)} : Set E3) = 0 := measure_singleton 0
    refine lintegral_mono_ae ?_
    have hae : ∀ᵐ Δ : E3 ∂volume, Δ ≠ 0 := by
      rw [ae_iff]; simp [hzero]
    filter_upwards [hae] with Δ hΔ
    rw [Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hbd a₁ a₂ b hbend i j Δ hΔ
    have hnorm_ge : Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2) ≤ ‖Δ‖ := by
      rw [← Real.sqrt_sq (norm_nonneg Δ), norm_sq_E3]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Δ 0)])
    have hexp_le : Real.exp (-(F / 4) * ‖Δ‖) ≤
        Real.exp (-(F / 4) * Real.sqrt (Δ 1 ^ 2 + Δ 2 ^ 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hnsq : ‖Δ‖ ^ 2 = Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 := norm_sq_E3 Δ
    rw [e3ToProd_apply, ← hnsq]
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC.le)
      (sq_nonneg _))
  have hg_lt : ∫⁻ q : ℝ × (ℝ × ℝ), g q < ⊤ := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hg_meas.aemeasurable]
    have hpolar := lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ => ∫⁻ d₀ : ℝ, g (d₀, p))
    rw [← hpolar, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod_symm _ (by
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((hg_meas.comp (measurable_id.prodMap continuous_polarCoord_symm.measurable)
          |>.lintegral_prod_left').comp measurable_id) |>.aemeasurable)]
    -- Compute inner `d₀` integral on `r > 0`:
    -- `∫ d₀, C exp(-(F/4) r) / (d₀² + r²) = C π exp(-(F/4) r) / r`
    have hinner : ∀ (θ : ℝ) (r : ℝ), 0 < r →
        ENNReal.ofReal r * (∫⁻ d₀ : ℝ, g (d₀, polarCoord.symm (r, θ))) =
          ENNReal.ofReal (C * Real.pi * Real.exp (-(F / 4) * r)) := by
      intro θ r hr
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ; linear_combination r ^ 2 * this
      have hsqrt : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
        rw [hsq, Real.sqrt_sq hr.le]
      have hrew : (fun d₀ : ℝ => g (d₀, polarCoord.symm (r, θ))) =
          fun d₀ : ℝ => ENNReal.ofReal (C * Real.exp (-(F / 4) * r) / r ^ 2) *
            ENNReal.ofReal ((1 + (d₀ / r) ^ 2)⁻¹) := by
        ext d₀
        dsimp only [g]
        rw [polarCoord_symm_apply]
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity), hsqrt]
        congr 1
        have hden : d₀ ^ 2 + (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
            r ^ 2 * (1 + (d₀ / r) ^ 2) := by
          have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := hsq
          field_simp [hr.ne']; linarith
        rw [hden]; field_simp [hr.ne', (show (0 : ℝ) < 1 + (d₀ / r) ^ 2 by positivity).ne']
      have hmeas_inv : Measurable (fun d₀ : ℝ => ENNReal.ofReal ((1 + (d₀ / r) ^ 2)⁻¹)) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_const.add ((continuous_id.div_const r).pow 2)).inv₀
            fun _ => (by positivity : (0 : ℝ) < 1 + _ ^ 2).ne').measurable)
      rw [hrew, lintegral_const_mul _ hmeas_inv]
      have hsub : ∫⁻ d₀ : ℝ, ENNReal.ofReal ((1 + (d₀ / r) ^ 2)⁻¹) =
          ENNReal.ofReal r * ENNReal.ofReal Real.pi := by
        have hint : Integrable (fun d₀ : ℝ => (1 + (d₀ / r) ^ 2)⁻¹) :=
          (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hr.ne')).congr
            (.of_forall fun d₀ => by simp [div_eq_inv_mul])
        rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ => by positivity)]
        have hval : ∫ d₀ : ℝ, (1 + (d₀ / r) ^ 2)⁻¹ = r * Real.pi := by
          have h1 : (fun d₀ : ℝ => (1 + (d₀ / r) ^ 2)⁻¹) =
              fun d₀ : ℝ => (1 + (r⁻¹ * d₀) ^ 2)⁻¹ := by
            funext d₀; simp [div_eq_inv_mul]
          rw [h1, Measure.integral_comp_mul_left (fun t : ℝ => (1 + t ^ 2)⁻¹) r⁻¹,
            integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hr, smul_eq_mul]
        rw [hval, ENNReal.ofReal_mul hr.le]
      rw [hsub, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hr.ne']
    have hstep1 : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r * (∫⁻ d₀ : ℝ, g (d₀, polarCoord.symm (r, θ))) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.pi * Real.exp (-(F / 4) * r)) := by
      have hcongr : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r * (∫⁻ d₀ : ℝ, g (d₀, polarCoord.symm (r, θ))) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.pi * Real.exp (-(F / 4) * r)) := by
        intro θ
        exact setLIntegral_congr_fun measurableSet_Ioi fun r hr => hinner θ r hr
      simp_rw [hcongr]
      rw [setLIntegral_const, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
        mul_comm]
    have hexp_int : IntegrableOn (fun r : ℝ => C * Real.pi * Real.exp (-(F / 4) * r))
        (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (show -(F / 4) < 0 by linarith) 0).const_mul (C * Real.pi)
    have hfin : ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (C * Real.pi * Real.exp (-(F / 4) * r)) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hexp_int (.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
    simp only [smul_eq_mul]
    rw [hstep1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  exact lt_of_le_of_lt hdom hg_lt

/-! ## Section 3: Physical-Space Operator `N_frozen = B_F^* χ² B_F`, Fourier & `L² ↔ H¹_F` -/

/-- Exact physical-space frozen curved scattering normal operator
`(N_frozen u)_i(x) = ∑ j, ∫ Δ, K_{ij}(Δ) u_j(x + Δ)` on 6-component symmetric 2-tensor fields. -/
noncomputable def frozenNormalOp (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ)
    (u : Fin 6 → E3 → ℂ) : Fin 6 → E3 → ℂ :=
  fun i x => ∑ j : Fin 6,
    ∫ Δ : E3, ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)

/-- Equivalent Schwartz-kernel representation
`(N_frozen u)_i(x) = ∑ j, ∫ y, K_{ij}(y - x) u_j(y)`. -/
lemma frozenNormalOp_eq_integral_sub (F a₁ a₂ b S : ℝ) (χ : ℝ → ℝ)
    (u : Fin 6 → E3 → ℂ) (i : Fin 6) (x : E3) :
    frozenNormalOp F a₁ a₂ b S χ u i x =
      ∑ j : Fin 6, ∫ y : E3, ((frozenNormalKernel F a₁ a₂ b S χ i j (y - x) : ℝ) : ℂ) * u j y := by
  unfold frozenNormalOp
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := integral_add_left_eq_self (μ := (volume : Measure E3))
    (fun y : E3 => ((frozenNormalKernel F a₁ a₂ b S χ i j (y - x) : ℝ) : ℂ) * u j y) x
  simpa only [add_sub_cancel_left] using h

lemma integral_parabolicTensorVec_mul_gauss {F a₁ a₂ b ξ e₁ e₂ lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (i : Fin 6) :
    ∫ s : ℝ, parabolicTensorVec a₁ a₂ b lam θ s i *
        parabolicGaussKernel F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
          (e₁ * Real.cos θ + e₂ * Real.sin θ) lam s =
      parabolicGaussFactor F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
        (e₁ * Real.cos θ + e₂ * Real.sin θ) lam *
        rayVec F a₁ a₂ b ξ e₁ e₂ θ i := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  fin_cases i
  · have h := integral_parabolicGauss_two hF hκ ξ q lam
    simp only [parabolicTensorVec, rayVec]
    rw [h]; ring
  · have h := integral_parabolicGauss_zero hF hκ ξ q lam
    simp only [parabolicTensorVec, rayVec]
    rw [integral_const_mul, h]; ring
  · have h := integral_parabolicGauss_zero hF hκ ξ q lam
    simp only [parabolicTensorVec, rayVec]
    rw [integral_const_mul, h]; ring
  · have h := integral_parabolicGauss_one hF hκ ξ q lam
    simp only [parabolicTensorVec, rayVec]
    calc ∫ s : ℝ, ((Real.sqrt 2 : ℝ) : ℂ) * (((lam + 2 * κ * s) * Real.cos θ : ℝ) : ℂ) *
            parabolicGaussKernel F κ ξ q lam s
        = (((Real.sqrt 2 : ℝ) : ℂ) * (Real.cos θ : ℂ)) *
            ∫ s : ℝ, (((lam + 2 * κ * s : ℝ) : ℂ) * parabolicGaussKernel F κ ξ q lam s) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun s => ?_); push_cast; ring
      _ = _ := by rw [h]; ring
  · have h := integral_parabolicGauss_one hF hκ ξ q lam
    simp only [parabolicTensorVec, rayVec]
    calc ∫ s : ℝ, ((Real.sqrt 2 : ℝ) : ℂ) * (((lam + 2 * κ * s) * Real.sin θ : ℝ) : ℂ) *
            parabolicGaussKernel F κ ξ q lam s
        = (((Real.sqrt 2 : ℝ) : ℂ) * (Real.sin θ : ℂ)) *
            ∫ s : ℝ, (((lam + 2 * κ * s : ℝ) : ℂ) * parabolicGaussKernel F κ ξ q lam s) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun s => ?_); push_cast; ring
      _ = _ := by rw [h]; ring
  · have h := integral_parabolicGauss_zero hF hκ ξ q lam
    simp only [parabolicTensorVec, rayVec]
    rw [integral_const_mul, h]; ring

lemma integrable_parabolicTensorVec_mul_gauss {F a₁ a₂ b ξ e₁ e₂ lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (i : Fin 6) :
    Integrable (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i *
      parabolicGaussKernel F (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) ξ
        (e₁ * Real.cos θ + e₂ * Real.sin θ) lam s) := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hcont : Continuous (fun s : ℝ =>
      parabolicTensorVec a₁ a₂ b lam θ s i * parabolicGaussKernel F κ ξ q lam s) := by
    have hv : Continuous (fun s : ℝ => parabolicTensorVec a₁ a₂ b lam θ s i) := by
      fin_cases i <;> (unfold parabolicTensorVec; dsimp only; fun_prop)
    have hg : Continuous (fun s : ℝ => parabolicGaussKernel F κ ξ q lam s) := by
      unfold parabolicGaussKernel; fun_prop
    exact hv.mul hg
  have hdom : Integrable (fun s : ℝ =>
      2 * (1 + 2 * lam ^ 2 + 8 * κ ^ 2 * s ^ 2) *
        Real.exp (-(F * κ / 2) * s ^ 2 + F * lam ^ 2 / (2 * κ))) := by
    have h1 : Integrable (fun s : ℝ => Real.exp (-(F * κ / 2) * s ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    have h2 : Integrable (fun s : ℝ => s ^ 2 * Real.exp (-(F * κ / 2) * s ^ 2)) := by
      have ha : 0 < F * κ / 4 := by positivity
      refine ((integrable_exp_neg_mul_sq ha).const_mul (1 / (F * κ / 4))).mono'
        ((by fun_prop : Continuous fun s : ℝ =>
          s ^ 2 * Real.exp (-(F * κ / 2) * s ^ 2)).aestronglyMeasurable) (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hp := pow_le_exp_mul 1 ha (sq_nonneg s)
      simp only [pow_one, Nat.cast_one] at hp
      have hexp : Real.exp (-(F * κ / 2) * s ^ 2) =
          Real.exp (-(F * κ / 4) * s ^ 2) * Real.exp (-(F * κ / 4) * s ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv : Real.exp ((F * κ / 4) * s ^ 2) * Real.exp (-(F * κ / 4) * s ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc s ^ 2 * Real.exp (-(F * κ / 2) * s ^ 2)
          = (s ^ 2 * Real.exp (-(F * κ / 4) * s ^ 2)) * Real.exp (-(F * κ / 4) * s ^ 2) := by
            rw [hexp]; ring
        _ ≤ (((1 / (F * κ / 4)) * Real.exp ((F * κ / 4) * s ^ 2)) *
              Real.exp (-(F * κ / 4) * s ^ 2)) * Real.exp (-(F * κ / 4) * s ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = (1 / (F * κ / 4)) * Real.exp (-(F * κ / 4) * s ^ 2) := by
            rw [mul_assoc (1 / (F * κ / 4)), hinv, mul_one]
    have hrew : (fun s : ℝ => 2 * (1 + 2 * lam ^ 2 + 8 * κ ^ 2 * s ^ 2) *
        Real.exp (-(F * κ / 2) * s ^ 2 + F * lam ^ 2 / (2 * κ))) =
        fun s : ℝ =>
          (2 * (1 + 2 * lam ^ 2) * Real.exp (F * lam ^ 2 / (2 * κ))) *
            Real.exp (-(F * κ / 2) * s ^ 2) +
          (16 * κ ^ 2 * Real.exp (F * lam ^ 2 / (2 * κ))) *
            (s ^ 2 * Real.exp (-(F * κ / 2) * s ^ 2)) := by
      ext s; rw [Real.exp_add]; ring
    rw [hrew]
    exact (h1.const_mul _).add (h2.const_mul _)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun s => ?_)
  rw [norm_mul, parabolicTensorVec_eq_kernelTensorVec, Complex.norm_real, Real.norm_eq_abs]
  have hgnorm : ‖parabolicGaussKernel F κ ξ q lam s‖ = Real.exp (-F * (lam * s + κ * s ^ 2)) := by
    unfold parabolicGaussKernel
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zParam]
    ring
  rw [hgnorm]
  have hvec := abs_kernelTensorVec_le (v := lam + 2 * κ * s)
    (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) i
  have hvsq : (lam + 2 * κ * s) ^ 2 ≤ 2 * lam ^ 2 + 8 * κ ^ 2 * s ^ 2 := by
    nlinarith [sq_nonneg (lam - 2 * κ * s)]
  have hexp : Real.exp (-F * (lam * s + κ * s ^ 2)) ≤
      Real.exp (-(F * κ / 2) * s ^ 2 + F * lam ^ 2 / (2 * κ)) := by
    refine Real.exp_le_exp.2 ?_
    have hsq : 0 ≤ F / (2 * κ) * (lam + κ * s) ^ 2 := by positivity
    have halg : F / (2 * κ) * (lam + κ * s) ^ 2 =
        -(F * κ / 2) * s ^ 2 + F * lam ^ 2 / (2 * κ) - (-F * (lam * s + κ * s ^ 2)) := by
      field_simp [hκ.ne']; ring
    linarith
  exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)

lemma inner_kernel_fourier_1d {F a₁ a₂ b ξ e₁ e₂ lam θ : ℝ}
    (hF : 0 < F) (hκ : 0 < bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) (i j : Fin 6) :
    ((1 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      ∫ r : ℝ, ∫ u : ℝ,
        ((Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) *
          Real.exp (-F * (u ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) +
            bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r ^ 2 / 2)) *
          kernelTensorVec (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
            (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
            (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((ξ * (r * u) + (e₁ * Real.cos θ + e₂ * Real.sin θ) * r : ℝ) : ℂ)) =
      ((Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) *
        Real.exp (F * lam ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) : ℝ) : ℂ) *
        starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  set gs : ℝ → ℂ := fun s =>
    starRingEnd ℂ (parabolicTensorVec a₁ a₂ b lam θ s i * parabolicGaussKernel F κ ξ q lam s)
  set gt : ℝ → ℂ := fun t =>
    parabolicTensorVec a₁ a₂ b lam θ t j * parabolicGaussKernel F κ ξ q lam t
  have hgs_int : Integrable gs :=
    Complex.conjCLE.integrable_comp_iff.2
      (integrable_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) (lam := lam) (ξ := ξ)
        hF hκ i)
  have hgt_int : Integrable gt :=
    integrable_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) (lam := lam) (ξ := ξ)
      hF hκ j
  -- Step 1: Change inner variable `u = 2 * κ * s + κ * r + lam` (scaling `2 * κ` cancels `1/(2*κ)`)
  have hinner_eq : ∀ r : ℝ,
      ((1 / (2 * κ) : ℝ) : ℂ) * ∫ u : ℝ,
        ((Real.exp (F * lam ^ 2 / (2 * κ)) *
          Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
          kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ)) =
      ∫ s : ℝ, gs s * gt (s + r) := by
    intro r
    set H : ℝ → ℂ := fun u =>
      ((Real.exp (F * lam ^ 2 / (2 * κ)) *
        Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
        kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
        kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ))
    have hshift : ∫ s : ℝ, H (2 * κ * s + (κ * r + lam)) =
        (|(2 * κ)⁻¹| : ℝ) • ∫ u : ℝ, H u := by
      have h2 := integral_add_right_eq_self (μ := (volume : Measure ℝ)) H (κ * r + lam)
      have h3 := Measure.integral_comp_mul_left (fun y : ℝ => H (y + (κ * r + lam))) (2 * κ)
      rw [h3, h2]
    rw [abs_of_pos (inv_pos.2 (mul_pos two_pos hκ))] at hshift
    have hsmul : ((1 / (2 * κ) : ℝ) : ℂ) * ∫ u : ℝ, H u = ((2 * κ)⁻¹ : ℝ) • ∫ u : ℝ, H u := by
      rw [Complex.real_smul, one_div]
    rw [hsmul, ← hshift]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only [H, gs, gt]
    rw [map_mul, parabolicTensorVec_eq_kernelTensorVec, parabolicTensorVec_eq_kernelTensorVec,
      Complex.conj_ofReal]
    have hv1 : 2 * κ * s + (κ * r + lam) - κ * r = lam + 2 * κ * s := by ring
    have hv2 : 2 * κ * s + (κ * r + lam) + κ * r = lam + 2 * κ * (s + r) := by ring
    rw [hv1, hv2]
    have hexp_comb :
        ((Real.exp (F * lam ^ 2 / (2 * κ)) *
            Real.exp (-F * ((2 * κ * s + (κ * r + lam)) ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ξ * (r * (2 * κ * s + (κ * r + lam))) + q * r : ℝ) : ℂ)) =
        starRingEnd ℂ (parabolicGaussKernel F κ ξ q lam s) *
          parabolicGaussKernel F κ ξ q lam (s + r) := by
      unfold parabolicGaussKernel
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Real.exp_add, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, zParam]
        field_simp [hκ.ne']
        ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.conj_im, zParam]
        ring
    have hpull :
        ((Real.exp (F * lam ^ 2 / (2 * κ)) *
            Real.exp (-F * ((2 * κ * s + (κ * r + lam)) ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
            kernelTensorVec (lam + 2 * κ * s) (Real.cos θ) (Real.sin θ) i *
            kernelTensorVec (lam + 2 * κ * (s + r)) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ξ * (r * (2 * κ * s + (κ * r + lam))) + q * r : ℝ) : ℂ)) =
        ((kernelTensorVec (lam + 2 * κ * s) (Real.cos θ) (Real.sin θ) i : ℝ) : ℂ) *
          ((kernelTensorVec (lam + 2 * κ * (s + r)) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
          (((Real.exp (F * lam ^ 2 / (2 * κ)) *
            Real.exp (-F * ((2 * κ * s + (κ * r + lam)) ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((ξ * (r * (2 * κ * s + (κ * r + lam))) + q * r : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hpull, hexp_comb]; ring
  rw [← integral_const_mul]
  simp_rw [hinner_eq]
  -- Step 2: Fubini swap `∫ r, ∫ s, gs s * gt (s + r) = (∫ s, gs s) * (∫ t, gt t)`
  have hprod_int : Integrable (fun p : ℝ × ℝ => gs p.2 * gt (p.2 + p.1)) := by
    have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.2 + p.1)) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        measurePreserving_prod_add_swap (volume : Measure ℝ) (volume : Measure ℝ)
    have hbase : Integrable (fun q : ℝ × ℝ => gs q.1 * gt q.2) := hgs_int.mul_prod hgt_int
    exact hmp.integrable_comp_of_integrable hbase
  rw [integral_integral_swap hprod_int]
  have hshift_r : ∀ s : ℝ, ∫ r : ℝ, gs s * gt (s + r) = gs s * ∫ t : ℝ, gt t := by
    intro s
    rw [integral_const_mul, integral_add_left_eq_self gt s]
  simp_rw [hshift_r]
  rw [integral_mul_const]
  -- Step 3: Evaluate both 1D Gaussian moments via `#1677`
  have hs_eval : ∫ s : ℝ, gs s =
      starRingEnd ℂ (parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ i) := by
    dsimp only [gs]
    rw [integral_conj, integral_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) hF hκ i]
  have ht_eval : ∫ t : ℝ, gt t =
      parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ j :=
    integral_parabolicTensorVec_mul_gauss (e₁ := e₁) (e₂ := e₂) hF hκ j
  rw [hs_eval, ht_eval, map_mul]
  have hmod : starRingEnd ℂ (parabolicGaussFactor F κ ξ q lam) *
      parabolicGaussFactor F κ ξ q lam =
      ((‖parabolicGaussFactor F κ ξ q lam‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  calc starRingEnd ℂ (parabolicGaussFactor F κ ξ q lam) *
          starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) *
          (parabolicGaussFactor F κ ξ q lam * rayVec F a₁ a₂ b ξ e₁ e₂ θ j)
      = (starRingEnd ℂ (parabolicGaussFactor F κ ξ q lam) * parabolicGaussFactor F κ ξ q lam) *
          starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by ring
    _ = ((‖parabolicGaussFactor F κ ξ q lam‖ ^ 2 : ℝ) : ℂ) *
          starRingEnd ℂ (rayVec F a₁ a₂ b ξ e₁ e₂ θ i) * rayVec F a₁ a₂ b ξ e₁ e₂ θ j := by
        rw [hmod]
    _ = _ := by rw [norm_sq_parabolicGaussFactor hF hκ ξ q lam]

noncomputable def polarG (F a₁ a₂ b S ξ e₁ e₂ : ℝ) (χ : ℝ → ℝ) (i j : Fin 6)
    (θ r u : ℝ) : ℂ :=
  let κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  let q := e₁ * Real.cos θ + e₂ * Real.sin θ
  ((chiMoment F S χ κ / κ *
    Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
    kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
    kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ))

lemma polarG_int_and_unif_bound
    {F κ_min κ_max a₁ a₂ b S ξ e₁ e₂ : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) :
    (∀ θ : ℝ, Integrable (fun p : ℝ × ℝ => polarG F a₁ a₂ b S ξ e₁ e₂ χ i j θ p.1 p.2)) ∧
      ∃ M_unif a_r_min a_u_min : ℝ, 0 ≤ M_unif ∧ 0 < a_r_min ∧ 0 < a_u_min ∧
        ∀ θ r u : ℝ, ‖polarG F a₁ a₂ b S ξ e₁ e₂ χ i j θ r u‖ ≤
          M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) := by
  have hG_int_θ : ∀ θ : ℝ,
      Integrable (fun p : ℝ × ℝ => polarG F a₁ a₂ b S ξ e₁ e₂ χ i j θ p.1 p.2) := by
    intro θ
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
    have hcont : Continuous (fun p : ℝ × ℝ => polarG F a₁ a₂ b S ξ e₁ e₂ χ i j θ p.1 p.2) := by
      have hv1 : Continuous (fun p : ℝ × ℝ =>
          kernelTensorVec (p.2 - κ * p.1) (Real.cos θ) (Real.sin θ) i) := by
        fin_cases i <;> (unfold kernelTensorVec; dsimp only; fun_prop)
      have hv2 : Continuous (fun p : ℝ × ℝ =>
          kernelTensorVec (p.2 + κ * p.1) (Real.cos θ) (Real.sin θ) j) := by
        fin_cases j <;> (unfold kernelTensorVec; dsimp only; fun_prop)
      unfold polarG
      exact (Complex.continuous_ofReal.comp
        (((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul hv1).mul hv2)).mul
        (Complex.continuous_exp.comp (by fun_prop))
    set a_r : ℝ := F * κ / 4
    set a_u : ℝ := F / (4 * κ)
    have har : 0 < a_r := by positivity
    have hau : 0 < a_u := by positivity
    set M0 : ℝ := (|chiMoment F S χ κ| / κ) * 48 * (1 + (2 / a_u) ^ 2 + (2 / a_r) ^ 2 * κ ^ 4)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        M0 * (Real.exp (-a_r * p.1 ^ 2) * Real.exp (-a_u * p.2 ^ 2))) :=
      ((integrable_exp_neg_mul_sq har).mul_prod (integrable_exp_neg_mul_sq hau)).const_mul M0
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨r, u⟩ => ?_)
    unfold polarG
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hphase : ‖Complex.exp (Complex.I *
        ((ξ * (r * u) + (e₁ * Real.cos θ + e₂ * Real.sin θ) * r : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hphase, mul_one, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hκp,
      abs_of_pos (Real.exp_pos _)]
    have hv1 := abs_kernelTensorVec_le (v := u - κ * r)
      (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) i
    have hv2 := abs_kernelTensorVec_le (v := u + κ * r)
      (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) j
    have hprod_v : (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)) ≤
        48 * (1 + u ^ 4 + κ ^ 4 * r ^ 4) := by
      have hkp := kernel_poly_prod_le u (κ * r)
      have heq : (κ * r) ^ 4 = κ ^ 4 * r ^ 4 := mul_pow κ r 4
      linarith
    have hexp_split : Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) =
        (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) *
          (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [a_r, a_u]; field_simp [hκp.ne']; ring
    have habs_poly : (1 + u ^ 4 + κ ^ 4 * r ^ 4) *
        (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) ≤
        1 + (2 / a_u) ^ 2 + (2 / a_r) ^ 2 * κ ^ 4 := by
      have he1 : Real.exp (-a_r * r ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul]; exact neg_nonpos.2 (mul_nonneg har.le (sq_nonneg r))
      have he2 : Real.exp (-a_u * u ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul]; exact neg_nonpos.2 (mul_nonneg hau.le (sq_nonneg u))
      have hu4 : u ^ 4 * Real.exp (-a_u * u ^ 2) ≤ (2 / a_u) ^ 2 := by
        have hp := pow_le_exp_mul 2 hau (sq_nonneg u)
        have hinv : Real.exp (a_u * u ^ 2) * Real.exp (-a_u * u ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        calc u ^ 4 * Real.exp (-a_u * u ^ 2)
            = (u ^ 2) ^ 2 * Real.exp (-a_u * u ^ 2) := by ring
          _ ≤ ((2 / a_u) ^ 2 * Real.exp (a_u * u ^ 2)) * Real.exp (-a_u * u ^ 2) :=
              mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
          _ = (2 / a_u) ^ 2 := by rw [mul_assoc, hinv, mul_one]
      have hr4 : r ^ 4 * Real.exp (-a_r * r ^ 2) ≤ (2 / a_r) ^ 2 := by
        have hp := pow_le_exp_mul 2 har (sq_nonneg r)
        have hinv : Real.exp (a_r * r ^ 2) * Real.exp (-a_r * r ^ 2) = 1 := by
          rw [← Real.exp_add]; simp
        calc r ^ 4 * Real.exp (-a_r * r ^ 2)
            = (r ^ 2) ^ 2 * Real.exp (-a_r * r ^ 2) := by ring
          _ ≤ ((2 / a_r) ^ 2 * Real.exp (a_r * r ^ 2)) * Real.exp (-a_r * r ^ 2) :=
              mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
          _ = (2 / a_r) ^ 2 := by rw [mul_assoc, hinv, mul_one]
      have t1 : 1 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) ≤ 1 := by
        rw [one_mul]
        exact (mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)
      have t2 : u ^ 4 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) ≤ (2 / a_u) ^ 2 := by
        calc u ^ 4 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2))
            = Real.exp (-a_r * r ^ 2) * (u ^ 4 * Real.exp (-a_u * u ^ 2)) := by ring
          _ ≤ 1 * (2 / a_u) ^ 2 := mul_le_mul he1 hu4 (by positivity) zero_le_one
          _ = (2 / a_u) ^ 2 := one_mul _
      have t3 : κ ^ 4 * r ^ 4 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) ≤
          (2 / a_r) ^ 2 * κ ^ 4 := by
        calc κ ^ 4 * r ^ 4 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2))
            = κ ^ 4 * (Real.exp (-a_u * u ^ 2) * (r ^ 4 * Real.exp (-a_r * r ^ 2))) := by ring
          _ ≤ κ ^ 4 * (1 * (2 / a_r) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul he2 hr4 (by positivity) zero_le_one)
                (by positivity)
          _ = (2 / a_r) ^ 2 * κ ^ 4 := by ring
      linarith
    calc |chiMoment F S χ κ| / κ * Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
            |kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i| *
            |kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j|
        ≤ (|chiMoment F S χ κ| / κ) * Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
            (48 * (1 + u ^ 4 + κ ^ 4 * r ^ 4)) := by
          have hv12 := (mul_le_mul hv1 hv2 (abs_nonneg _) (by positivity)).trans hprod_v
          have h12 := mul_le_mul_of_nonneg_left hv12
            (show 0 ≤ |chiMoment F S χ κ| / κ * Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2))
              by positivity)
          linarith
      _ = (|chiMoment F S χ κ| / κ) * 48 *
            ((1 + u ^ 4 + κ ^ 4 * r ^ 4) * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2))) *
            (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) := by
          rw [hexp_split]; ring
      _ ≤ M0 * (Real.exp (-a_r * r ^ 2) * Real.exp (-a_u * u ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp only [M0]
          have := mul_le_mul_of_nonneg_left habs_poly
            (show 0 ≤ |chiMoment F S χ κ| / κ * 48 by positivity)
          linarith
  refine ⟨hG_int_θ, ?_⟩
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin ((hbend 0).1.trans (hbend 0).2)
  have hchi_nn : 0 ≤ ∫ lam in (-S)..S, χ lam ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  set M_χ : ℝ := Real.exp (F * S ^ 2 / (2 * κ_min)) * (∫ lam in (-S)..S, χ lam ^ 2) + 1
  set a_r_min : ℝ := F * κ_min / 4
  set a_u_min : ℝ := F / (4 * κ_max)
  have har_min : 0 < a_r_min := by positivity
  have hau_min : 0 < a_u_min := by positivity
  set M_unif : ℝ := (M_χ / κ_min) * 48 * (1 + (2 / a_u_min) ^ 2 + (2 / a_r_min) ^ 2 * κ_max ^ 4)
  refine ⟨M_unif, a_r_min, a_u_min, by dsimp only [M_unif]; positivity,
    har_min, hau_min, fun θ r u => ?_⟩
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
  have hchi_bd := chiMoment_bounds hF hκmin hS (hbend θ).1 (hbend θ).2 hχ_cont
  have hchi_le : |chiMoment F S χ κ| ≤ M_χ := by
    rw [abs_of_nonneg hchi_bd.1]; linarith [hchi_bd.2]
  unfold polarG
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hphase : ‖Complex.exp (Complex.I *
      ((ξ * (r * u) + (e₁ * Real.cos θ + e₂ * Real.sin θ) * r : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [hphase, mul_one, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hκp,
    abs_of_pos (Real.exp_pos _)]
  have hv1 := abs_kernelTensorVec_le (v := u - κ * r)
    (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) i
  have hv2 := abs_kernelTensorVec_le (v := u + κ * r)
    (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) j
  have hprod_v : (2 * (1 + (u - κ * r) ^ 2)) * (2 * (1 + (u + κ * r) ^ 2)) ≤
      48 * (1 + u ^ 4 + κ_max ^ 4 * r ^ 4) := by
    have hkp := kernel_poly_prod_le u (κ * r)
    have hκ4 : κ ^ 4 ≤ κ_max ^ 4 := pow_le_pow_left₀ hκp.le (hbend θ).2 4
    have hpow : (κ * r) ^ 4 ≤ κ_max ^ 4 * r ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hκ4 (by positivity)
    linarith
  have hexp_le : Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) ≤
      (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) *
        (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : u ^ 2 / (2 * κ_max) ≤ u ^ 2 / (2 * κ) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith [(hbend θ).2])
    have h2 : κ_min * r ^ 2 / 2 ≤ κ * r ^ 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbend θ).1 (sq_nonneg r))
        (by norm_num)
    have heq1 : -a_r_min * r ^ 2 + -a_u_min * u ^ 2 + (-a_r_min * r ^ 2 + -a_u_min * u ^ 2) =
        -F * (u ^ 2 / (2 * κ_max) + κ_min * r ^ 2 / 2) := by
      dsimp only [a_r_min, a_u_min]; field_simp [hκmax.ne']; ring
    rw [heq1]
    have hsum : u ^ 2 / (2 * κ_max) + κ_min * r ^ 2 / 2 ≤ u ^ 2 / (2 * κ) + κ * r ^ 2 / 2 :=
      add_le_add h1 h2
    have hFmul := mul_le_mul_of_nonneg_left hsum hF.le
    linarith
  have habs_poly : (1 + u ^ 4 + κ_max ^ 4 * r ^ 4) *
      (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) ≤
      1 + (2 / a_u_min) ^ 2 + (2 / a_r_min) ^ 2 * κ_max ^ 4 := by
    have he1 : Real.exp (-a_r_min * r ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.2 (mul_nonneg har_min.le (sq_nonneg r))
    have he2 : Real.exp (-a_u_min * u ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.2 (mul_nonneg hau_min.le (sq_nonneg u))
    have hu4 : u ^ 4 * Real.exp (-a_u_min * u ^ 2) ≤ (2 / a_u_min) ^ 2 := by
      have hp := pow_le_exp_mul 2 hau_min (sq_nonneg u)
      have hinv : Real.exp (a_u_min * u ^ 2) * Real.exp (-a_u_min * u ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc u ^ 4 * Real.exp (-a_u_min * u ^ 2)
          = (u ^ 2) ^ 2 * Real.exp (-a_u_min * u ^ 2) := by ring
        _ ≤ ((2 / a_u_min) ^ 2 * Real.exp (a_u_min * u ^ 2)) * Real.exp (-a_u_min * u ^ 2) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = (2 / a_u_min) ^ 2 := by rw [mul_assoc, hinv, mul_one]
    have hr4 : r ^ 4 * Real.exp (-a_r_min * r ^ 2) ≤ (2 / a_r_min) ^ 2 := by
      have hp := pow_le_exp_mul 2 har_min (sq_nonneg r)
      have hinv : Real.exp (a_r_min * r ^ 2) * Real.exp (-a_r_min * r ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc r ^ 4 * Real.exp (-a_r_min * r ^ 2)
          = (r ^ 2) ^ 2 * Real.exp (-a_r_min * r ^ 2) := by ring
        _ ≤ ((2 / a_r_min) ^ 2 * Real.exp (a_r_min * r ^ 2)) * Real.exp (-a_r_min * r ^ 2) :=
            mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = (2 / a_r_min) ^ 2 := by rw [mul_assoc, hinv, mul_one]
    have t1 : 1 * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) ≤ 1 := by
      rw [one_mul]; exact (mul_le_mul he1 he2 (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)
    have t2 : u ^ 4 * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) ≤
        (2 / a_u_min) ^ 2 := by
      calc u ^ 4 * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2))
          = Real.exp (-a_r_min * r ^ 2) * (u ^ 4 * Real.exp (-a_u_min * u ^ 2)) := by ring
        _ ≤ 1 * (2 / a_u_min) ^ 2 := mul_le_mul he1 hu4 (by positivity) zero_le_one
        _ = (2 / a_u_min) ^ 2 := one_mul _
    have t3 : κ_max ^ 4 * r ^ 4 * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) ≤
        (2 / a_r_min) ^ 2 * κ_max ^ 4 := by
      calc κ_max ^ 4 * r ^ 4 * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2))
          = κ_max ^ 4 * (Real.exp (-a_u_min * u ^ 2) * (r ^ 4 * Real.exp (-a_r_min * r ^ 2))) := by
            ring
        _ ≤ κ_max ^ 4 * (1 * (2 / a_r_min) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul he2 hr4 (by positivity) zero_le_one)
              (by positivity)
        _ = (2 / a_r_min) ^ 2 * κ_max ^ 4 := by ring
    linarith
  have hdiv_le : |chiMoment F S χ κ| / κ ≤ M_χ / κ_min :=
    div_le_div₀ (by positivity) hchi_le hκmin (hbend θ).1
  calc |chiMoment F S χ κ| / κ * Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
          |kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i| *
          |kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j|
      ≤ (M_χ / κ_min) *
          ((Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) *
            (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2))) *
          (48 * (1 + u ^ 4 + κ_max ^ 4 * r ^ 4)) := by
        have hv12 := (mul_le_mul hv1 hv2 (abs_nonneg _) (by positivity)).trans hprod_v
        have h12 := mul_le_mul hdiv_le hexp_le (Real.exp_pos _).le (by positivity)
        have h3 := mul_le_mul h12 hv12 (by positivity) (by positivity)
        linarith
    _ = (M_χ / κ_min) * 48 *
          ((1 + u ^ 4 + κ_max ^ 4 * r ^ 4) *
            (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2))) *
          (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) := by ring
    _ ≤ M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [M_unif]
        have := mul_le_mul_of_nonneg_left habs_poly (show 0 ≤ (M_χ / κ_min) * 48 by positivity)
        linarith

lemma polarG_joint_cont
    {F κ_min κ_max a₁ a₂ b S ξ e₁ e₂ : ℝ} (hκmin : 0 < κ_min)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => polarG F a₁ a₂ b S ξ e₁ e₂ χ i j q.1.2 q.1.1 q.2) := by
  have hbc : Continuous (fun θ : ℝ => bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) := by
    unfold bendForm; fun_prop
  have hchi_c : Continuous (fun θ : ℝ => chiMoment F S χ
      (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ))) := by
    have h2ne : ∀ p : ℝ × ℝ, 2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1) ≠ 0 :=
      fun p => mul_ne_zero two_ne_zero (lt_of_lt_of_le hκmin (hbend p.1).1).ne'
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        χ p.2 ^ 2 *
          Real.exp (F * p.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos p.1) (Real.sin p.1)))) :=
      ((hχ_cont.comp continuous_snd).pow 2).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_snd.pow 2)).div
          (continuous_const.mul (hbc.comp continuous_fst)) h2ne))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-S) S
  have hκ_c : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2)) :=
    hbc.comp (continuous_snd.comp continuous_fst)
  have hκ_ne : ∀ q : (ℝ × ℝ) × ℝ, bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) ≠ 0 :=
    fun q => (lt_of_lt_of_le hκmin (hbend q.1.2).1).ne'
  have hvec_c : ∀ (s : ℝ) (k : Fin 6), Continuous (fun q : (ℝ × ℝ) × ℝ =>
      kernelTensorVec (q.2 + s * bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)
        (Real.cos q.1.2) (Real.sin q.1.2) k) := by
    intro s k
    fin_cases k <;> (unfold kernelTensorVec bendForm; dsimp only; fun_prop)
  unfold polarG
  have hvec1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      kernelTensorVec (q.2 - bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)
        (Real.cos q.1.2) (Real.sin q.1.2) i) := by
    simpa [sub_eq_add_neg, neg_mul] using hvec_c (-1) i
  have hvec2 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      kernelTensorVec (q.2 + bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1)
        (Real.cos q.1.2) (Real.sin q.1.2) j) := by
    simpa [one_mul] using hvec_c 1 j
  have hexp_r : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Real.exp (-F * (q.2 ^ 2 / (2 * bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2)) +
        bendForm a₁ a₂ b (Real.cos q.1.2) (Real.sin q.1.2) * q.1.1 ^ 2 / 2))) :=
    Real.continuous_exp.comp (continuous_const.mul
      (((continuous_snd.pow 2).div (continuous_const.mul hκ_c)
          fun q => mul_ne_zero two_ne_zero (hκ_ne q)).add
        ((hκ_c.mul ((continuous_fst.comp continuous_fst).pow 2)).div_const 2)))
  exact (Complex.continuous_ofReal.comp
    ((((((hchi_c.comp (continuous_snd.comp continuous_fst)).div hκ_c hκ_ne).mul hexp_r).mul
      hvec1).mul hvec2))).mul
    (Complex.continuous_exp.comp (by fun_prop))

/-- **Exact Fourier transform of `frozenNormalKernel`**:
`∫ Δ : E3, K_{ij}(Δ) * e^{2π i ⟨Δ, ν⟩} = a_N(2π ν)_{ij}` with the exact `scatChiWeight F S χ`
weight arising from `N_frozen = B_F^* χ² B_F`. -/
theorem fourier_frozenNormalKernel
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (i j : Fin 6) (ν : E3) :
    ∫ Δ : E3,
      ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      scatNormalMatSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (scatChiWeight F S χ) i j := by
  set ξ : ℝ := 2 * Real.pi * ν 0
  set e₁ : ℝ := 2 * Real.pi * ν 1
  set e₂ : ℝ := 2 * Real.pi * ν 2
  have hK_int := integrable_frozenNormalKernel hF hκmin hS hbend hχ_cont i j
  have hchar_cont : Continuous (fun Δ : E3 => (Real.fourierChar (inner ℝ Δ ν) : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  have hfull_int : Integrable (fun Δ : E3 =>
      ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ)) := by
    refine (hK_int.norm).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK_int.aestronglyMeasurable).mul
        hchar_cont.aestronglyMeasurable) (.of_forall fun Δ => ?_)
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
  -- Step 1: Map `E3 ≃ᵐ ℝ × (ℝ × ℝ)` and Fubini to put `ℝ × ℝ` outside
  have hprod_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      ((frozenNormalKernel F a₁ a₂ b S χ i j (e3ToProd.symm q) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm q) ν) : ℂ)) :=
    volume_preserving_e3ToProd.symm.integrable_comp_of_integrable hfull_int
  have hstep1 : ∫ Δ : E3,
      ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ Δ ν) : ℂ) =
      ∫ p : ℝ × ℝ, ∫ d₀ : ℝ,
        ((frozenNormalKernel F a₁ a₂ b S χ i j (e3ToProd.symm (d₀, p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, p)) ν) : ℂ) := by
    rw [← volume_preserving_e3ToProd.symm.integral_comp e3ToProd.symm.measurableEmbedding]
    exact integral_prod_symm _ hprod_int
  -- Step 2: 2D polar coordinates on `ℝ × ℝ` (`integral_comp_polarCoord_symm`)
  rw [hstep1, ← integral_comp_polarCoord_symm]
  -- Simplify integrand on `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π` via `d₀ = r * u`
  set G : ℝ → ℝ → ℝ → ℂ := polarG F a₁ a₂ b S ξ e₁ e₂ χ i j
  have hpolar_eq : ∀ p ∈ polarCoord.target,
      p.1 • ∫ d₀ : ℝ,
        ((frozenNormalKernel F a₁ a₂ b S χ i j (e3ToProd.symm (d₀, polarCoord.symm p)) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm p)) ν) : ℂ) =
      ∫ u : ℝ, G p.2 p.1 u := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    dsimp only at hr ⊢
    set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
    set q := e₁ * Real.cos θ + e₂ * Real.sin θ
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; linear_combination r ^ 2 * this
    have hsqrt : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
      rw [hsq, Real.sqrt_sq hr.le]
    have hmul := Measure.integral_comp_mul_left (fun d₀ : ℝ =>
      ((frozenNormalKernel F a₁ a₂ b S χ i j
          (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ)) r
    rw [abs_of_pos (inv_pos.2 hr)] at hmul
    have hr_cancel : r • ∫ d₀ : ℝ,
        ((frozenNormalKernel F a₁ a₂ b S χ i j
            (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ (e3ToProd.symm (d₀, polarCoord.symm (r, θ))) ν) : ℂ) =
        r ^ 2 • ∫ u : ℝ,
          ((frozenNormalKernel F a₁ a₂ b S χ i j
              (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) : ℝ) : ℂ) *
            (Real.fourierChar (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) := by
      rw [hmul, smul_smul]
      congr 1; field_simp [hr.ne']
    rw [hr_cancel, ← integral_smul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    have he := e3ToProd_symm_apply (r * u) (polarCoord.symm (r, θ))
    have he1 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 1 = r * Real.cos θ := by
      rw [he.2.1, polarCoord_symm_apply]
    have he2 : (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) 2 = r * Real.sin θ := by
      rw [he.2.2, polarCoord_symm_apply]
    have hinner_val : inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν =
        (r * u) * ν 0 + (r * Real.cos θ) * ν 1 + (r * Real.sin θ) * ν 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, he.1, he1, he2]
      ring
    have hchar_eq : (Real.fourierChar
        (inner ℝ (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) ν) : ℂ) =
        Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ)) := by
      rw [hinner_val, Real.fourierChar_apply]
      congr 1; dsimp only [ξ, e₁, e₂, q]; push_cast; ring
    have hK_val : frozenNormalKernel F a₁ a₂ b S χ i j
        (e3ToProd.symm (r * u, polarCoord.symm (r, θ))) =
        (chiMoment F S χ κ / (κ * r ^ 2)) *
          Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
          kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
          kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j := by
      unfold frozenNormalKernel
      simp only [he.1, he1, he2, hsq, Real.sqrt_sq hr.le,
        (pow_pos hr 2).ne', ↓reduceIte, mul_div_cancel_left₀ _ hr.ne']
      rfl
    dsimp only
    rw [hK_val, hchar_eq, Complex.real_smul]
    dsimp only [G, polarG]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    congr 1
    dsimp only [κ]
    field_simp [hr.ne']
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpolar_eq,
    polarCoord_target]
  -- Integrability and joint continuity of `G` via extracted helpers
  obtain ⟨hG_int_θ, M_unif, a_r_min, a_u_min, hMunif_nn, har_min, hau_min, hG_bound_unif⟩ :=
    polarG_int_and_unif_bound (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hF hκmin hS hbend hχ_cont i j
  have hG_joint_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => G q.1.2 q.1.1 q.2) :=
    polarG_joint_cont (F := F) (S := S) (ξ := ξ) (e₁ := e₁) (e₂ := e₂) hκmin hbend hχ_cont i j
  have hG_u_int : ∀ θ r : ℝ, Integrable (fun u : ℝ => ‖G θ r u‖) volume := by
    intro θ r
    have hslice : Continuous (fun u : ℝ => ((r, θ), u)) :=
      continuous_const.prodMk continuous_id
    have hcont_u := hG_joint_cont.comp hslice
    dsimp only [Function.comp_def] at hcont_u
    have hdom_u : Integrable (fun u : ℝ =>
        M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2))) volume :=
      ((integrable_exp_neg_mul_sq hau_min).const_mul (Real.exp (-a_r_min * r ^ 2))).const_mul M_unif
    refine hdom_u.mono' hcont_u.norm.aestronglyMeasurable (.of_forall fun u => ?_)
    rw [norm_norm]
    exact hG_bound_unif θ r u
  have hF_polar_int : IntegrableOn (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hmeas : StronglyMeasurable (fun p : ℝ × ℝ => ∫ u : ℝ, G p.2 p.1 u) :=
      hG_joint_cont.stronglyMeasurable.integral_prod_right
    have hI_u : 0 ≤ ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hdom : IntegrableOn (fun p : ℝ × ℝ =>
        (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * p.1 ^ 2))
        (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
      have hr_int : IntegrableOn (fun r : ℝ =>
          (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2))
          (Ioi (0 : ℝ)) volume :=
        ((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn
      have hθ_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      simpa only [mul_one] using hr_int.mul_prod hθ_int
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ⟨r, θ⟩ => ?_)
    calc ‖∫ u : ℝ, G θ r u‖
        ≤ ∫ u : ℝ, ‖G θ r u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
          integral_mono (hG_u_int θ r)
            (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _) (hG_bound_unif θ r)
      _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
          rw [integral_const_mul, integral_const_mul]; ring
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
  -- Step 4: Convert `θ ∈ Ioo (-π) π` to `0..(2π)` by `2π`-periodicity & fold `r < 0` via `θ + π`
  set fθ : ℝ → ℂ := fun θ => ∫ r in Ioi (0 : ℝ), ∫ u : ℝ, G θ r u
  have hfθ_per : Function.Periodic fθ (2 * Real.pi) := by
    intro θ; dsimp only [fθ, G, polarG]
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hfθ_pi : ∀ θ : ℝ, fθ (θ + Real.pi) = ∫ r in Iic (0 : ℝ), ∫ u : ℝ, G θ r u := by
    intro θ
    dsimp only [fθ]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun r : ℝ => ∫ u : ℝ, G θ r u)
    rw [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [← integral_neg_eq_self (f := fun u : ℝ => G θ (-r) u)]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only [G, polarG]
    rw [Real.cos_add_pi, Real.sin_add_pi]
    have hκ : bendForm a₁ a₂ b (-Real.cos θ) (-Real.sin θ) =
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) := by unfold bendForm; ring
    rw [hκ, neg_sq, neg_sq]
    have hv1 : -u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * (-r) =
        -(u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by ring
    have hv2 : -u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * (-r) =
        -(u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r) := by ring
    have hneg1 : kernelTensorVec (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) i =
        kernelTensorVec (-(u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r))
        (Real.cos θ) (Real.sin θ) i := by
      have := kernelTensorVec_neg (u - bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) i
      simpa [neg_neg] using this.symm
    have hneg2 : kernelTensorVec (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) j =
        kernelTensorVec (-(u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r))
        (Real.cos θ) (Real.sin θ) j := by
      have := kernelTensorVec_neg (u + bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * r)
        (-Real.cos θ) (-Real.sin θ) j
      simpa [neg_neg] using this.symm
    rw [hv1, hv2, ← hneg1, ← hneg2]
    congr 2; push_cast; ring
  have hθ_to_02pi : ∫ θ in Ioo (-Real.pi) Real.pi, fθ θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
    have h1 := hfθ_per.intervalIntegral_add_eq (-Real.pi) 0
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
    exact h1
  have hfθ_int : IntervalIntegrable fθ volume 0 (2 * Real.pi) := by
    have hsm : StronglyMeasurable fθ := by
      have hG_sm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2) := by
        have hswap : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1), q.2)) := by fun_prop
        exact (hG_joint_cont.comp hswap).stronglyMeasurable
      exact hG_sm.integral_prod_right.integral_prod_right
    have hbd_c : ∀ θ : ℝ, ‖fθ θ‖ ≤
        (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) := by
      intro θ
      calc ‖∫ r in Ioi (0 : ℝ), ∫ u : ℝ, G θ r u‖
          ≤ ∫ r in Ioi (0 : ℝ), ‖∫ u : ℝ, G θ r u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ),
              (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
            refine setIntegral_mono_on (hG_int_θ θ).integral_prod_left.norm.integrableOn
              (((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn) measurableSet_Ioi
              fun r _ => ?_
            calc ‖∫ u : ℝ, G θ r u‖
                ≤ ∫ u : ℝ, ‖G θ r u‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
                  integral_mono (hG_u_int θ r)
                    (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _)
                    (hG_bound_unif θ r)
              _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
                    Real.exp (-a_r_min * r ^ 2) := by
                  rw [integral_const_mul, integral_const_mul]; ring
        _ ≤ ∫ r : ℝ, (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              Real.exp (-a_r_min * r ^ 2) :=
            setIntegral_le_integral ((integrable_exp_neg_mul_sq har_min).const_mul _)
              (.of_forall fun _ => mul_nonneg (mul_nonneg hMunif_nn
                (integral_nonneg fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
        _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) :=
            integral_const_mul _ _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hsm.aestronglyMeasurable (.of_forall hbd_c)
  have hfold : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G θ r u := by
    have hshift_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ (θ + Real.pi) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
      have h1 := intervalIntegral.integral_comp_add_right fθ Real.pi (a := 0) (b := 2 * Real.pi)
      rw [zero_add, add_comm (2 * Real.pi) Real.pi] at h1
      rw [h1, hfθ_per.intervalIntegral_add_eq Real.pi 0, zero_add]
    have hfθ_int_pi : IntervalIntegrable (fun θ => fθ (θ + Real.pi)) volume 0 (2 * Real.pi) := by
      have hsm : StronglyMeasurable (fun θ => fθ (θ + Real.pi)) := by
        have hG_sm : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => G (q.1.1 + Real.pi) q.1.2 q.2) := by
          have hswap : Continuous (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1 + Real.pi), q.2)) := by
            fun_prop
          exact (hG_joint_cont.comp hswap).stronglyMeasurable
        exact hG_sm.integral_prod_right.integral_prod_right
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine (integrableOn_const
        (C := (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
          ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
        hsm.aestronglyMeasurable (.of_forall fun θ => ?_)
      calc ‖fθ (θ + Real.pi)‖
          ≤ ∫ r in Ioi (0 : ℝ), ‖∫ u : ℝ, G (θ + Real.pi) r u‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ r in Ioi (0 : ℝ),
              (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) * Real.exp (-a_r_min * r ^ 2) := by
            refine setIntegral_mono_on (hG_int_θ (θ + Real.pi)).integral_prod_left.norm.integrableOn
              (((integrable_exp_neg_mul_sq har_min).const_mul _).integrableOn) measurableSet_Ioi
              fun r _ => ?_
            calc ‖∫ u : ℝ, G (θ + Real.pi) r u‖
                ≤ ∫ u : ℝ, ‖G (θ + Real.pi) r u‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ u : ℝ, M_unif * (Real.exp (-a_r_min * r ^ 2) * Real.exp (-a_u_min * u ^ 2)) :=
                  integral_mono (hG_u_int (θ + Real.pi) r)
                    (((integrable_exp_neg_mul_sq hau_min).const_mul _).const_mul _)
                    (hG_bound_unif (θ + Real.pi) r)
              _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
                    Real.exp (-a_r_min * r ^ 2) := by
                  rw [integral_const_mul, integral_const_mul]; ring
        _ ≤ ∫ r : ℝ, (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              Real.exp (-a_r_min * r ^ 2) :=
            setIntegral_le_integral ((integrable_exp_neg_mul_sq har_min).const_mul _)
              (.of_forall fun _ => mul_nonneg (mul_nonneg hMunif_nn
                (integral_nonneg fun _ => (Real.exp_pos _).le)) (Real.exp_pos _).le)
        _ = (M_unif * ∫ u : ℝ, Real.exp (-a_u_min * u ^ 2)) *
              ∫ r : ℝ, Real.exp (-a_r_min * r ^ 2) :=
            integral_const_mul _ _
    have hadd : ∫ θ in (0 : ℝ)..(2 * Real.pi), (fθ (θ + Real.pi) + fθ θ) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ := by
      rw [intervalIntegral.integral_add hfθ_int_pi hfθ_int, hshift_pi]; ring
    have hhalf : ∫ θ in (0 : ℝ)..(2 * Real.pi), fθ θ =
        (1 / 2 : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (fθ (θ + Real.pi) + fθ θ) := by
      rw [hadd]; ring
    rw [hhalf, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    rw [hfθ_pi θ]
    dsimp only [fθ]
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hG_int_θ θ).integral_prod_left.integrableOn
      (hG_int_θ θ).integral_prod_left.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  change ∫ θ in Ioo (-Real.pi) Real.pi, fθ θ = _
  rw [hθ_to_02pi, hfold]
  -- Step 5: For each `θ`, pull `chiMoment` out and evaluate via `inner_kernel_fourier_1d`!
  unfold scatNormalMatSym
  refine intervalIntegral.integral_congr fun θ _ => ?_
  set κ := bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)
  set q := e₁ * Real.cos θ + e₂ * Real.sin θ
  have hκp : 0 < κ := lt_of_lt_of_le hκmin (hbend θ).1
  have hSle : -S ≤ S := by linarith
  -- Factor `chiMoment F S χ κ` out of `G θ r u`
  set G0 : ℝ → ℝ → ℂ := fun r u =>
    ((Real.exp (-F * (u ^ 2 / (2 * κ) + κ * r ^ 2 / 2)) *
      kernelTensorVec (u - κ * r) (Real.cos θ) (Real.sin θ) i *
      kernelTensorVec (u + κ * r) (Real.cos θ) (Real.sin θ) j : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ξ * (r * u) + q * r : ℝ) : ℂ))
  have hfactor_G : (1 / 2 : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G θ r u =
      ((chiMoment F S χ κ : ℝ) : ℂ) *
        (((1 / (2 * κ) : ℝ) : ℂ) * ∫ r : ℝ, ∫ u : ℝ, G0 r u) := by
    have h1 : ∀ r : ℝ, ∫ u : ℝ, G θ r u =
        ((chiMoment F S χ κ / κ : ℝ) : ℂ) * ∫ u : ℝ, G0 r u := by
      intro r
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only [G, polarG, G0, κ, q]
      rw [← mul_assoc (a := ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) /
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) : ℝ) : ℂ)), ← Complex.ofReal_mul]
      congr 1
      congr 1
      ring
    simp_rw [h1]
    rw [integral_const_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    push_cast; ring
  rw [hfactor_G]
  -- Evaluate `((1/(2κ)) : ℂ) * ∫ r, ∫ u, G0 r u` by setting `lam = 0` in `inner_kernel_fourier_1d`!
  have h0 := inner_kernel_fourier_1d (F := F) (a₁ := a₁) (a₂ := a₂) (b := b)
    (ξ := ξ) (e₁ := e₁) (e₂ := e₂) (lam := 0) (θ := θ) hF hκp i j
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Real.exp_zero, one_mul, mul_one] at h0
  dsimp only [G0, κ, q] at h0 ⊢
  rw [h0, scatChiWeight_eq_chiMoment]
  have hcoeff : ((chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      ((Real.pi / (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖) *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) =
      ((Real.pi / bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) *
        chiMoment F S χ (bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ)) : ℝ) : ℂ) *
      ((1 / ‖zParam F ξ‖ *
        Real.exp (-(F * (e₁ * Real.cos θ + e₂ * Real.sin θ) ^ 2) /
          (2 * bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) * ‖zParam F ξ‖ ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hκp.ne', (norm_zParam_pos hF ξ).ne']
  rw [← mul_assoc, ← mul_assoc, hcoeff, ← Complex.ofReal_mul]
  congr 3
  ring

/-- `L¹(ℝ³)` integrability of `frozenNormalOp` for Schwartz inputs `u : Fin 6 → 𝓢(E3, ℂ)`. -/
theorem integrable_frozenNormalOp
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (u : Fin 6 → 𝓢(E3, ℂ)) (i : Fin 6) :
    Integrable (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) := by
  unfold frozenNormalOp
  refine integrable_sum_fin6 fun j => ?_
  have hK := integrable_frozenNormalKernel hF hκmin hS hbend hχ_cont i j
  have hKc : Integrable (fun Δ : E3 => ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ)) :=
    hK.ofReal
  have hbase : Integrable (fun q : E3 × E3 =>
      ((frozenNormalKernel F a₁ a₂ b S χ i j q.2 : ℝ) : ℂ) * u j q.1) :=
    (u j).integrable.mul_prod hKc |>.congr (.of_forall fun _ => mul_comm _ _)
  have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
  have hprod : Integrable (fun p : E3 × E3 =>
      ((frozenNormalKernel F a₁ a₂ b S χ i j p.2 : ℝ) : ℂ) * u j (p.1 + p.2)) :=
    hmp.integrable_comp_of_integrable hbase
  exact hprod.integral_prod_left

/-- **Exact Fourier multiplier formula for `frozenNormalOp`**:
`𝓕 (N_frozen u)_i(ν) = a_N(2π ν) (𝓕 u(ν))_i`. -/
theorem fourier_frozenNormalOp
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (u : Fin 6 → 𝓢(E3, ℂ)) (i : Fin 6) (ν : E3) :
    𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν =
      scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν) i := by
  have hterm : ∀ j : Fin 6,
      𝓕 (fun x : E3 => ∫ Δ : E3,
          ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)) ν =
        scatNormalMatSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (scatChiWeight F S χ) i j * 𝓕 (u j : E3 → ℂ) ν := by
    intro j
    have hK := integrable_frozenNormalKernel hF hκmin hS hbend hχ_cont i j
    have hKc : Integrable (fun Δ : E3 => ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ)) :=
      hK.ofReal
    have hbase : Integrable (fun q : E3 × E3 =>
        ((frozenNormalKernel F a₁ a₂ b S χ i j q.2 : ℝ) : ℂ) * u j q.1) :=
      (u j).integrable.mul_prod hKc |>.congr (.of_forall fun _ => mul_comm _ _)
    have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2)) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
    have hprod : Integrable (fun p : E3 × E3 =>
        ((frozenNormalKernel F a₁ a₂ b S χ i j p.2 : ℝ) : ℂ) * u j (p.1 + p.2)) :=
      hmp.integrable_comp_of_integrable hbase
    have hchar_c : Continuous (fun p : E3 × E3 => Real.fourierChar (-inner ℝ p.1 ν)) :=
      Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg
    have hprod_f : Integrable (fun p : E3 × E3 =>
        Real.fourierChar (-inner ℝ p.1 ν) •
          (((frozenNormalKernel F a₁ a₂ b S χ i j p.2 : ℝ) : ℂ) * u j (p.1 + p.2))) := by
      refine hprod.mono (hchar_c.aestronglyMeasurable.smul hprod.aestronglyMeasurable)
        (.of_forall fun p => ?_)
      rw [Circle.norm_smul]
    rw [Real.fourier_eq]
    have hpull : ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
        (∫ Δ : E3, ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)) =
        ∫ x : E3, ∫ Δ : E3, Real.fourierChar (-inner ℝ x ν) •
          (((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)) := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, integral_const_mul]
    rw [hpull, integral_integral_swap hprod_f]
    have hinner : ∀ Δ : E3,
        ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
          (((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)) =
        (((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) *
          (Real.fourierChar (inner ℝ Δ ν) : ℂ)) * 𝓕 (u j : E3 → ℂ) ν := by
      intro Δ
      have hshift := integral_add_right_eq_self (μ := (volume : Measure E3)) (fun y : E3 =>
        Real.fourierChar (-inner ℝ (y - Δ) ν) •
          (((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j y)) Δ
      simp only [add_sub_cancel_right] at hshift
      rw [hshift, Real.fourier_eq (u j : E3 → ℂ) ν, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have hlin : -inner ℝ (y - Δ) ν = inner ℝ Δ ν + (-inner ℝ y ν) := by
        rw [inner_sub_left]; ring
      simp only [Circle.smul_def, smul_eq_mul, hlin, AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
    simp_rw [hinner]
    rw [integral_mul_const, fourier_frozenNormalKernel hF hκmin hS hbend hχ_cont i j ν]
  have hsum_int : ∀ j : Fin 6, Integrable (fun x : E3 =>
      ∫ Δ : E3, ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)) := by
    intro j
    have hKc : Integrable (fun Δ : E3 => ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ)) :=
      (integrable_frozenNormalKernel hF hκmin hS hbend hχ_cont i j).ofReal
    have hbase : Integrable (fun q : E3 × E3 =>
        ((frozenNormalKernel F a₁ a₂ b S χ i j q.2 : ℝ) : ℂ) * u j q.1) :=
      (u j).integrable.mul_prod hKc |>.congr (.of_forall fun _ => mul_comm _ _)
    have hmp : MeasurePreserving (fun p : E3 × E3 => (p.1 + p.2, p.2)) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        measurePreserving_add_prod (volume : Measure E3) (volume : Measure E3)
    exact (hmp.integrable_comp_of_integrable hbase).integral_prod_left
  unfold frozenNormalOp scatNormalOpSym
  rw [Real.fourier_eq]
  have hpush : ∫ x : E3, Real.fourierChar (-inner ℝ x ν) •
      (∑ j : Fin 6, ∫ Δ : E3, ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)) =
      ∑ j : Fin 6, 𝓕 (fun x : E3 =>
        ∫ Δ : E3, ((frozenNormalKernel F a₁ a₂ b S χ i j Δ : ℝ) : ℂ) * u j (x + Δ)) ν := by
    simp_rw [Finset.smul_sum]
    rw [integral_sum_fin6 fun j => ?_]
    · refine Finset.sum_congr rfl fun j _ => (Real.fourier_eq _ _).symm
    · refine (hsum_int j).mono
        ((Real.continuous_fourierChar.comp
          (continuous_inner.comp
            (continuous_id.prodMk continuous_const)).neg).aestronglyMeasurable.smul
          (hsum_int j).aestronglyMeasurable) (.of_forall fun x => ?_)
      rw [Circle.norm_smul]
  rw [hpush]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- Exact `L²` norm squared of a 6-component symmetric 2-tensor field on `ℝ³`. -/
noncomputable def l2NormSq6 (u : Fin 6 → E3 → ℂ) : ℝ :=
  ∫ x : E3, normSq6 (fun i => u i x)

/-- Weighted `H¹_F` norm squared of a 6-component symmetric 2-tensor field on `ℝ³`. -/
noncomputable def h1SobolevNormSq6 (F : ℝ) (w : Fin 6 → E3 → ℂ) : ℝ :=
  ∫ ν : E3,
    (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
      normSq6 (fun i => 𝓕 (w i) ν)

lemma l2NormSq6_eq_fourier (u : Fin 6 → 𝓢(E3, ℂ)) :
    l2NormSq6 (fun i => u i) = ∫ ν : E3, normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
  unfold l2NormSq6 normSq6
  have hi_x : ∀ i : Fin 6, Integrable (fun x : E3 => ‖u i x‖ ^ 2) := fun i =>
    ((u i).memLp 2).integrable_norm_pow two_ne_zero
  have hi_ν : ∀ i : Fin 6, Integrable (fun ν : E3 => ‖𝓕 (u i : E3 → ℂ) ν‖ ^ 2) := fun i =>
    (memLp_two_fourier (u i).integrable ((u i).memLp 2)).integrable_norm_pow two_ne_zero
  have hpl : ∀ i : Fin 6, ∫ x : E3, ‖u i x‖ ^ 2 = ∫ ν : E3, ‖𝓕 (u i : E3 → ℂ) ν‖ ^ 2 := fun i =>
    (integral_norm_sq_fourier_eq (u i).integrable ((u i).memLp 2)).symm
  have hx01 : Integrable (fun x : E3 => ‖u 0 x‖ ^ 2 + ‖u 1 x‖ ^ 2) := (hi_x 0).add (hi_x 1)
  have hx02 : Integrable (fun x : E3 => ‖u 0 x‖ ^ 2 + ‖u 1 x‖ ^ 2 + ‖u 2 x‖ ^ 2) :=
    hx01.add (hi_x 2)
  have hx03 : Integrable (fun x : E3 => ‖u 0 x‖ ^ 2 + ‖u 1 x‖ ^ 2 + ‖u 2 x‖ ^ 2 + ‖u 3 x‖ ^ 2) :=
    hx02.add (hi_x 3)
  have hx04 : Integrable (fun x : E3 =>
      ‖u 0 x‖ ^ 2 + ‖u 1 x‖ ^ 2 + ‖u 2 x‖ ^ 2 + ‖u 3 x‖ ^ 2 + ‖u 4 x‖ ^ 2) := hx03.add (hi_x 4)
  have hν01 : Integrable (fun ν : E3 => ‖𝓕 (u 0 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 1 : E3 → ℂ) ν‖ ^ 2) :=
    (hi_ν 0).add (hi_ν 1)
  have hν02 : Integrable (fun ν : E3 =>
      ‖𝓕 (u 0 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 1 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 2 : E3 → ℂ) ν‖ ^ 2) :=
    hν01.add (hi_ν 2)
  have hν03 : Integrable (fun ν : E3 =>
      ‖𝓕 (u 0 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 1 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 2 : E3 → ℂ) ν‖ ^ 2 +
        ‖𝓕 (u 3 : E3 → ℂ) ν‖ ^ 2) := hν02.add (hi_ν 3)
  have hν04 : Integrable (fun ν : E3 =>
      ‖𝓕 (u 0 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 1 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 2 : E3 → ℂ) ν‖ ^ 2 +
        ‖𝓕 (u 3 : E3 → ℂ) ν‖ ^ 2 + ‖𝓕 (u 4 : E3 → ℂ) ν‖ ^ 2) := hν03.add (hi_ν 4)
  rw [integral_add hx04 (hi_x 5), integral_add hx03 (hi_x 4), integral_add hx02 (hi_x 3),
    integral_add hx01 (hi_x 2), integral_add (hi_x 0) (hi_x 1),
    integral_add hν04 (hi_ν 5), integral_add hν03 (hi_ν 4), integral_add hν02 (hi_ν 3),
    integral_add hν01 (hi_ν 2), integral_add (hi_ν 0) (hi_ν 1),
    hpl 0, hpl 1, hpl 2, hpl 3, hpl 4, hpl 5]

private lemma integrable_normSq6_fourier_local (u : Fin 6 → 𝓢(E3, ℂ)) :
    Integrable (fun ν : E3 => normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
  unfold normSq6
  have hi : ∀ i : Fin 6, Integrable (fun ν : E3 => ‖𝓕 (u i : E3 → ℂ) ν‖ ^ 2) := fun i =>
    (memLp_two_fourier (u i).integrable ((u i).memLp 2)).integrable_norm_pow two_ne_zero
  exact (((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)).add (hi 4)).add (hi 5)

/-- **Exact physical-space Plancherel identification (`N_frozen = B_F^* χ² B_F`)**:
for any continuous slope cutoff `χ` supported in `[-S, S]` and any Schwartz symmetric 2-tensor
field `u : Fin 6 → 𝓢(E3, ℂ)`,
`∫ x, ⟨u(x), (N_frozen u)(x)⟩ = frozenNormalForm F a₁ a₂ b χ u`. -/
theorem frozenNormalOp_eq_frozenNormalForm
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_supp : ∀ lam : ℝ, S < |lam| → χ lam = 0)
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    ∫ x : E3, inner6 (fun i => u i x) (fun i => frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i x) =
      ((frozenNormalForm F a₁ a₂ b χ (fun i => u i) : ℝ) : ℂ) := by
  have hκle : κ_min ≤ κ_max := (hbend 0).1.trans (hbend 0).2
  have hκmax : 0 < κ_max := lt_of_lt_of_le hκmin hκle
  have hSle : -S ≤ S := by linarith
  -- Part A: Parseval `∫ x, conj(u i x) (N_frozen u) i x = ∫ ν, conj(𝓕 u i ν) 𝓕 (N_frozen u i) ν`
  have hparseval : ∀ i : Fin 6,
      ∫ x : E3, starRingEnd ℂ (u i x) * frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i x =
        ∫ ν : E3, starRingEnd ℂ (𝓕 (u i : E3 → ℂ) ν) *
          𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν := by
    intro i
    set g : E3 → ℂ := frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i
    have hg_int : Integrable g := integrable_frozenNormalOp hF hκmin hS hbend hχ_cont u i
    have hFu_int : Integrable (fun ν : E3 => 𝓕 (u i : E3 → ℂ) ν) := (𝓕 (u i)).integrable
    have hinv : ∀ x : E3, starRingEnd ℂ (u i x) =
        ∫ ν : E3, Real.fourierChar (-inner ℝ x ν) • starRingEnd ℂ (𝓕 (u i : E3 → ℂ) ν) := by
      intro x
      have h1 := congrFun ((u i).continuous.fourierInv_fourier_eq (u i).integrable
        (𝓕 (u i)).integrable) x
      change starRingEnd ℂ ((u i : E3 → ℂ) x) = _
      rw [← h1, Real.fourierInv_eq, ← integral_conj]
      refine integral_congr_ae (.of_forall fun ν => ?_)
      dsimp only
      simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj,
        Complex.conj_I, Complex.conj_ofReal, real_inner_comm ν x]
      congr 2; push_cast; ring
    have hprod_int : Integrable (fun p : E3 × E3 =>
        (Real.fourierChar (-inner ℝ p.1 p.2) • starRingEnd ℂ (𝓕 (u i : E3 → ℂ) p.2)) * g p.1) := by
      have hbase : Integrable (fun p : E3 × E3 =>
          g p.1 * starRingEnd ℂ (𝓕 (u i : E3 → ℂ) p.2)) :=
        hg_int.mul_prod (Complex.conjCLE.integrable_comp_iff.2 hFu_int)
      have hchar_c : Continuous (fun p : E3 × E3 => (Real.fourierChar (-inner ℝ p.1 p.2) : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_fst.prodMk continuous_snd)).neg)
      refine hbase.mono (by
        have h1 : AEStronglyMeasurable (fun p : E3 × E3 =>
            (Real.fourierChar (-inner ℝ p.1 p.2) : ℂ) *
              (g p.1 * starRingEnd ℂ (𝓕 (u i : E3 → ℂ) p.2))) volume :=
          hchar_c.aestronglyMeasurable.mul hbase.aestronglyMeasurable
        exact h1.congr (.of_forall fun p => by simp only [Circle.smul_def, smul_eq_mul]; ring))
        (.of_forall fun p => ?_)
      simp only [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, mul_comm]
      exact le_rfl
    calc ∫ x : E3, starRingEnd ℂ (u i x) * g x
        = ∫ x : E3, (∫ ν : E3, Real.fourierChar (-inner ℝ x ν) •
            starRingEnd ℂ (𝓕 (u i : E3 → ℂ) ν)) * g x := by
          refine integral_congr_ae (.of_forall fun x => ?_); dsimp only; rw [hinv x]
      _ = ∫ x : E3, ∫ ν : E3,
            (Real.fourierChar (-inner ℝ x ν) • starRingEnd ℂ (𝓕 (u i : E3 → ℂ) ν)) * g x := by
          refine integral_congr_ae (.of_forall fun x => ?_); dsimp only; rw [← integral_mul_const]
      _ = ∫ ν : E3, ∫ x : E3,
            (Real.fourierChar (-inner ℝ x ν) • starRingEnd ℂ (𝓕 (u i : E3 → ℂ) ν)) * g x :=
          integral_integral_swap hprod_int
      _ = ∫ ν : E3, starRingEnd ℂ (𝓕 (u i : E3 → ℂ) ν) * 𝓕 g ν := by
          refine integral_congr_ae (.of_forall fun ν => ?_)
          dsimp only
          rw [Real.fourier_eq g ν, ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun x => ?_)
          dsimp only
          simp only [Circle.smul_def, smul_eq_mul]; ring
  have hterm_x_int : ∀ i : Fin 6, Integrable (fun x : E3 =>
      starRingEnd ℂ (u i x) * frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i x) := by
    intro i
    have hg := integrable_frozenNormalOp hF hκmin hS hbend hχ_cont u i
    obtain ⟨B, hB⟩ := (u i).decay' 0 0
    refine (hg.norm.const_mul B).mono'
      ((Complex.continuous_conj.comp (u i).continuous).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_conj]
    have hux : ‖u i x‖ ≤ B := by
      have h0 := hB x
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact h0
    exact mul_le_mul_of_nonneg_right hux (norm_nonneg _)
  have hterm_ν_int : ∀ i : Fin 6, Integrable (fun ν : E3 =>
      starRingEnd ℂ (𝓕 (u i : E3 → ℂ) ν) *
        𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) := by
    intro i
    obtain ⟨C_N, hCN, hNbd⟩ := scatNormalOpSym_upper_bound hF hκmin hκle hS hχ_cont
    have hcont_F : Continuous (fun ν : E3 => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_frozenNormalOp hF hκmin hS hbend hχ_cont u i)
    refine ((integrable_normSq6_fourier_local u).const_mul (C_N / F)).mono'
      ((Complex.continuous_conj.comp (𝓕 (u i)).continuous).aestronglyMeasurable.mul
        hcont_F.aestronglyMeasurable) (.of_forall fun ν => ?_)
    rw [fourier_frozenNormalOp hF hκmin hS hbend hχ_cont u i ν, norm_mul, Complex.norm_conj]
    set R := Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
      (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)
    have hR_ge : F ≤ R := by
      have h1 : F ^ 2 ≤ R ^ 2 := by
        dsimp only [R]; rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (2 * Real.pi * ν 0),
          sq_nonneg (2 * Real.pi * ν 1), sq_nonneg (2 * Real.pi * ν 2)]
      nlinarith [Real.sqrt_nonneg (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
        (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)]
    have h1 := hNbd a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend
      (fun k => 𝓕 (u k : E3 → ℂ) ν)
    have hi_le : ‖𝓕 (u i : E3 → ℂ) ν‖ ≤ Real.sqrt (normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν)) :=
      Real.le_sqrt_of_sq_le (norm_sq_apply_le_normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν) i)
    have hN_le : ‖scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
        (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν) i‖ ≤
        (C_N / F) * Real.sqrt (normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν)) := by
      have hsq : ‖scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν) i‖ ^ 2 ≤
          normSq6 (scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν)) :=
        norm_sq_apply_le_normSq6 _ i
      have hdiv : C_N / R ≤ C_N / F := div_le_div_of_nonneg_left hCN.le hF hR_ge
      have hsq2 : ‖scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν) i‖ ^ 2 ≤
          ((C_N / F) * Real.sqrt (normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (normSq6_nonneg _)]
        exact (hsq.trans h1).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hdiv 2) (normSq6_nonneg _))
      exact le_of_sq_le_sq_nonneg (by positivity) hsq2
    calc ‖𝓕 (u i : E3 → ℂ) ν‖ *
            ‖scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
              (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν) i‖
        ≤ Real.sqrt (normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν)) *
            ((C_N / F) * Real.sqrt (normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν))) :=
          mul_le_mul hi_le hN_le (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = (C_N / F) * normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν) := by
          rw [mul_left_comm, Real.mul_self_sqrt (normSq6_nonneg _)]
  have hlhs_eq :
      ∫ x : E3, inner6 (fun i => u i x) (fun i => frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i x) =
        ((∫ ν : E3, scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν) : ℝ) : ℂ) := by
    unfold inner6
    rw [integral_sum_fin6 hterm_x_int]
    simp_rw [hparseval]
    rw [← integral_sum_fin6 hterm_ν_int]
    have hof : ((∫ ν : E3, scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0)
        (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (scatChiWeight F S χ)
        (fun i => 𝓕 (u i : E3 → ℂ) ν) : ℝ) : ℂ) =
        ∫ ν : E3, ((scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0)
          (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (scatChiWeight F S χ)
          (fun i => 𝓕 (u i : E3 → ℂ) ν) : ℝ) : ℂ) := by
      exact (integral_ofReal (𝕜 := ℂ)).symm
    rw [hof]
    refine integral_congr_ae (.of_forall fun ν => ?_)
    have hw_cont := continuous_scatChiWeight_bend (F := F) (S := S) hκmin (fun θ => (hbend θ).1)
      hχ_cont
    have h1 := inner6_scatNormalOpSym_self (ξ := 2 * Real.pi * ν 0) (e₁ := 2 * Real.pi * ν 1)
      (e₂ := 2 * Real.pi * ν 2) hF hκmin (fun θ => (hbend θ).1) hw_cont
      (fun k => 𝓕 (u k : E3 → ℂ) ν)
    dsimp only
    rw [← h1]
    unfold inner6
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fourier_frozenNormalOp hF hκmin hS hbend hχ_cont u i ν]
  rw [hlhs_eq]
  congr 1
  exact (frozenNormalForm_eq_scatWeighted hF hκmin hS hbend hχ_cont hχ_supp u).symm

/-- **Exact full-symbol quadratic-form identification**: integrating the Hermitian quadratic form
`⟨û(ν), a_F(2πν) û(ν)⟩` of `scatFullOpSym` (`a_F = a_N + a_G`) over `ν ∈ ℝ³` equals the exact sum
`frozenNormalForm F a₁ a₂ b χ u + negThreeHalfSobolevNormSq3 F (div_F^{curv} u)`. -/
theorem integral_inner6_scatFullOpSym_eq
    {F κ_min κ_max a₁ a₂ b S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max)
    (hS : 0 < S)
    (hbend : ∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
      bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_supp : ∀ lam : ℝ, S < |lam| → χ lam = 0)
    (u : Fin 6 → 𝓢(E3, ℂ)) :
    ∫ ν : E3, inner6 (fun i => 𝓕 (u i : E3 → ℂ) ν)
        (scatFullOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν)) =
      ((frozenNormalForm F a₁ a₂ b χ (fun i => u i) +
          negThreeHalfSobolevNormSq3 F (divScatCurvedOp F a₁ a₂ b (fun i => u i)) : ℝ) : ℂ) := by
  have hw_cont := continuous_scatChiWeight_bend (F := F) (S := S) hκmin (fun θ => (hbend θ).1)
    hχ_cont
  have hpt : ∀ ν : E3, inner6 (fun i => 𝓕 (u i : E3 → ℂ) ν)
      (scatFullOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν)) =
      ((scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν) +
        gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (fun i => 𝓕 (u i : E3 → ℂ) ν) : ℝ) : ℂ) := fun ν =>
    inner6_scatFullOpSym_self hF hκmin (fun θ => (hbend θ).1) hw_cont (fun i => 𝓕 (u i : E3 → ℂ) ν)
  simp_rw [hpt]
  obtain ⟨C_N, hCN, hNbd⟩ := scatNormalOpSym_upper_bound hF hκmin hκle hS hχ_cont
  obtain ⟨C_G, hCG, hGbd⟩ := scatGaugeOpSym_upper_bound hF (lt_of_lt_of_le hκmin hκle)
  have hQ_int : Integrable (fun ν : E3 =>
      scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
        (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    have hcont_F : Continuous (fun ν : E3 =>
        inner6 (fun i => 𝓕 (u i : E3 → ℂ) ν)
          (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν)) := by
      unfold inner6
      refine continuous_sum_fin6 fun i =>
        (Complex.continuous_conj.comp (𝓕 (u i)).continuous).mul
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (innerSL ℝ).continuous₂ (integrable_frozenNormalOp hF hκmin hS hbend hχ_cont u i))
    have hcont_re : Continuous (fun ν : E3 =>
        scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
      have heq : (fun ν : E3 =>
          scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν)) =
          fun ν : E3 => (inner6 (fun i => 𝓕 (u i : E3 → ℂ) ν)
            (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν)).re := by
        ext ν
        have hFN : (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) =
            scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
              (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
          ext i; exact fourier_frozenNormalOp hF hκmin hS hbend hχ_cont u i ν
        rw [hFN, inner6_scatNormalOpSym_self hF hκmin (fun θ => (hbend θ).1) hw_cont]
        simp
      rw [heq]; exact Complex.continuous_re.comp hcont_F
    refine ((integrable_normSq6_fourier_local u).const_mul (C_N / F)).mono'
      hcont_re.aestronglyMeasurable (.of_forall fun ν => ?_)
    have hcs := norm_inner6_le (fun i => 𝓕 (u i : E3 → ℂ) ν)
      (scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν))
    rw [inner6_scatNormalOpSym_self hF hκmin (fun θ => (hbend θ).1) hw_cont,
      Complex.norm_real] at hcs
    set R := Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
      (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)
    have hR_ge : F ≤ R :=
      le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _)
        (by
          dsimp only [R]; rw [Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (2 * Real.pi * ν 0),
          sq_nonneg (2 * Real.pi * ν 1), sq_nonneg (2 * Real.pi * ν 2)])
    have hbd := hNbd a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend
      (fun i => 𝓕 (u i : E3 → ℂ) ν)
    have hdiv : C_N / R ≤ C_N / F := div_le_div_of_nonneg_left hCN.le hF hR_ge
    have hsq : Real.sqrt (normSq6 (scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0)
        (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (scatChiWeight F S χ)
        (fun i => 𝓕 (u i : E3 → ℂ) ν))) ≤
        (C_N / F) * Real.sqrt (normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (normSq6_nonneg _)]
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hdiv 2) (normSq6_nonneg _))
    calc ‖scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν)‖
        ≤ Real.sqrt (normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) *
            ((C_N / F) * Real.sqrt (normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν))) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
      _ = (C_N / F) * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
          rw [mul_left_comm, Real.mul_self_sqrt (normSq6_nonneg _)]
  have hG_int : Integrable (fun ν : E3 =>
      gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
    have hcont_G : Continuous (fun ν : E3 =>
        gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
      have hzc : Continuous (fun ν : E3 => zParam F (2 * Real.pi * ν 0)) :=
        continuous_zParam_coord F
      have hRne : ∀ ν : E3, Real.sqrt (‖zParam F (2 * Real.pi * ν 0)‖ ^ 2 +
          (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 3 ≠ 0 := fun ν =>
        pow_ne_zero 3 (Real.sqrt_pos.2 (by
          have := norm_zParam_pos hF (2 * Real.pi * ν 0); positivity)).ne'
      have huF : ∀ i : Fin 6, Continuous (fun ν : E3 => 𝓕 (u i : E3 → ℂ) ν) := fun i =>
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (u i).integrable
      have h0 := huF 0; have h1 := huF 1; have h2 := huF 2
      have h3 := huF 3; have h4 := huF 4; have h5 := huF 5
      have hdiv : ∀ j : Fin 3, Continuous (fun ν : E3 =>
          divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun i => 𝓕 (u i : E3 → ℂ) ν) j) := fun j => by
        fin_cases j <;> (unfold divScatCurved; dsimp only; fun_prop)
      unfold gaugePenalty normSq3
      refine continuous_const.div ((Real.continuous_sqrt.comp
        (((hzc.norm.pow 2).add (by fun_prop)).add (by fun_prop))).pow 3) hRne |>.mul ?_
      exact (((hdiv 0).norm.pow 2).add ((hdiv 1).norm.pow 2)).add ((hdiv 2).norm.pow 2)
    refine ((integrable_normSq6_fourier_local u).const_mul (C_G / F)).mono'
      hcont_G.aestronglyMeasurable (.of_forall fun ν => ?_)
    have hcs := norm_inner6_le (fun i => 𝓕 (u i : E3 → ℂ) ν)
      (scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν))
    rw [inner6_scatGaugeOpSym_self, Complex.norm_real] at hcs
    set R := Real.sqrt (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 +
      (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2)
    have hR_ge : F ≤ R :=
      le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _)
        (by
          dsimp only [R]; rw [Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (2 * Real.pi * ν 0),
          sq_nonneg (2 * Real.pi * ν 1), sq_nonneg (2 * Real.pi * ν 2)])
    have hbd := hGbd a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
      (fun θ => ⟨le_trans hκmin.le (hbend θ).1, (hbend θ).2⟩) (fun i => 𝓕 (u i : E3 → ℂ) ν)
    have hdiv : C_G / R ≤ C_G / F := div_le_div_of_nonneg_left hCG.le hF hR_ge
    have hsq : Real.sqrt (normSq6 (scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0)
        (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) (fun i => 𝓕 (u i : E3 → ℂ) ν))) ≤
        (C_G / F) * Real.sqrt (normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (normSq6_nonneg _)]
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hdiv 2) (normSq6_nonneg _))
    calc ‖gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun i => 𝓕 (u i : E3 → ℂ) ν)‖
        ≤ Real.sqrt (normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν)) *
            ((C_G / F) * Real.sqrt (normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν))) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
      _ = (C_G / F) * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
          rw [mul_left_comm, Real.mul_self_sqrt (normSq6_nonneg _)]
  have hof : ∫ ν : E3,
      ((scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
          (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν) +
        gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (fun i => 𝓕 (u i : E3 → ℂ) ν) : ℝ) : ℂ) =
      ((∫ ν : E3,
        (scatNormalQuadWeighted F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (scatChiWeight F S χ) (fun i => 𝓕 (u i : E3 → ℂ) ν) +
          gaugePenalty F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun i => 𝓕 (u i : E3 → ℂ) ν)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hQ_int.add hG_int)
  rw [hof]
  congr 1
  rw [integral_add hQ_int hG_int,
    ← frozenNormalForm_eq_scatWeighted hF hκmin hS hbend hχ_cont hχ_supp u]
  congr 1
  unfold negThreeHalfSobolevNormSq3 gaugePenalty
  refine integral_congr_ae (.of_forall fun ν => ?_)
  have hdiv_eq : (fun j : Fin 3 => 𝓕 (divScatCurvedOp F a₁ a₂ b (fun i => u i) j) ν) =
      divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
    ext j; exact fourier_divScatCurvedOp F a₁ a₂ b u j ν
  dsimp only
  rw [hdiv_eq, norm_sq_zParam]

/-- **Unconditional `L² → H¹_F` operator bound for `frozenNormalOp`**:
`‖N_frozen u‖²_{H¹_F} ≤ C² ‖u‖²_{L²}` uniformly across all anisotropic strictly convex bends. -/
theorem frozenNormalOp_l2_to_h1_bound
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) :
    ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → 𝓢(E3, ℂ),
        h1SobolevNormSq6 F (frozenNormalOp F a₁ a₂ b S χ (fun i => u i)) ≤
          C ^ 2 * l2NormSq6 (fun i => u i) := by
  obtain ⟨C, hC, hN⟩ := scatNormalOpSym_upper_bound hF hκmin hκle hS hχ_cont
  refine ⟨C, hC, fun a₁ a₂ b hbend u => ?_⟩
  rw [l2NormSq6_eq_fourier u, ← integral_const_mul]
  unfold h1SobolevNormSq6
  have hcont_lhs : Continuous (fun ν : E3 =>
      (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
        normSq6 (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν)) := by
    have hFi : ∀ i : Fin 6, Continuous (fun ν : E3 =>
        𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) := fun i =>
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_frozenNormalOp hF hκmin hS hbend hχ_cont u i)
    have h6 : Continuous (fun ν : E3 =>
        normSq6 (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν)) := by
      unfold normSq6
      exact (((((hFi 0).norm.pow 2).add ((hFi 1).norm.pow 2)).add ((hFi 2).norm.pow 2)).add
        ((hFi 3).norm.pow 2)).add ((hFi 4).norm.pow 2) |>.add ((hFi 5).norm.pow 2)
    exact (by fun_prop : Continuous fun ν : E3 =>
      F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2).mul h6
  have hpt : ∀ ν : E3,
      (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
        normSq6 (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) ≤
      C ^ 2 * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
    intro ν
    have hF_eq : (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) =
        scatNormalOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν) :=
      funext fun i => fourier_frozenNormalOp hF hκmin hS hbend hχ_cont u i ν
    rw [hF_eq]
    set R2 := F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2
    have hR2_pos : 0 < R2 := by positivity
    have h1 := hN a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend
      (fun k => 𝓕 (u k : E3 → ℂ) ν)
    have h2 := mul_le_mul_of_nonneg_left h1 hR2_pos.le
    rw [div_pow, Real.sq_sqrt hR2_pos.le] at h2
    have hcancel : R2 * (C ^ 2 / R2 * normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν)) =
        C ^ 2 * normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν) := by
      field_simp [hR2_pos.ne']
    linarith
  have hint_lhs : Integrable (fun ν : E3 =>
      (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
        normSq6 (fun i => 𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν)) :=
    ((integrable_normSq6_fourier_local u).const_mul (C ^ 2)).mono' hcont_lhs.aestronglyMeasurable
      (.of_forall fun ν => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (normSq6_nonneg _))]
        exact hpt ν)
  exact integral_mono hint_lhs ((integrable_normSq6_fourier_local u).const_mul (C ^ 2)) hpt

/-- **Operator-Level `L² ↔ H¹_F` Equivalence for the Full Elliptic Operator
`A_F = N_frozen + d_F^{curv} M div_F^{curv}`**:
uniformly across all anisotropic strictly convex bends `κ_min ≤ κ(ω) ≤ κ_max`,
`c² ‖u‖²_{L²} ≤ ‖A_F u‖²_{H¹_F} ≤ C² ‖u‖²_{L²}`, where
`(𝓕 (A_F u))(ν) = 𝓕(N_frozen u)(ν) + a_G(2π ν) 𝓕 u(ν)`. -/
theorem frozenFullOp_l2_h1_equiv
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ c > 0, ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → 𝓢(E3, ℂ),
        c ^ 2 * l2NormSq6 (fun i => u i) ≤
          ∫ ν : E3,
            (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
              normSq6 (fun i =>
                𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
                  scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
                    (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i) ∧
        ∫ ν : E3,
            (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
              normSq6 (fun i =>
                𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
                  scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
                    (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i) ≤
          C ^ 2 * l2NormSq6 (fun i => u i) := by
  obtain ⟨c, hc, hlo⟩ := scatFullOpSym_lower_bound hF hκmin hκle hS hχ_cont hχ_pos
  obtain ⟨C, hC, hhi⟩ := scatFullOpSym_upper_bound hF hκmin hκle hS hχ_cont
  refine ⟨c, hc, C, hC, fun a₁ a₂ b hbend u => ?_⟩
  rw [l2NormSq6_eq_fourier u, ← integral_const_mul, ← integral_const_mul]
  have hcont_mid : Continuous (fun ν : E3 =>
      (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
        normSq6 (fun i =>
          𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
            scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
              (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i)) := by
    have hFi : ∀ i : Fin 6, Continuous (fun ν : E3 =>
        𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν) := fun i =>
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (integrable_frozenNormalOp hF hκmin hS hbend hχ_cont u i)
    have hGi : ∀ i : Fin 6, Continuous (fun ν : E3 =>
        scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (fun k => 𝓕 (u k : E3 → ℂ) ν) i) := fun i => by
      have hFu : ∀ k : Fin 6, Continuous (fun ν : E3 => 𝓕 (u k : E3 → ℂ) ν) :=
        fun k => (𝓕 (u k)).continuous
      have hzc : Continuous (fun ν : E3 => zParam F (2 * Real.pi * ν 0)) :=
        continuous_zParam_coord F
      have hRne : ∀ ν : E3, Real.sqrt (‖zParam F (2 * Real.pi * ν 0)‖ ^ 2 +
          (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) ^ 3 ≠ 0 := fun ν =>
        pow_ne_zero 3 (Real.sqrt_pos.2 (by
          have := norm_zParam_pos hF (2 * Real.pi * ν 0); positivity)).ne'
      have hdiv : ∀ j : Fin 3, Continuous (fun ν : E3 =>
          divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (fun k => 𝓕 (u k : E3 → ℂ) ν) j) := fun j => by
        fin_cases j <;> (unfold divScatCurved; dsimp only; fun_prop)
      have hd : Continuous (fun ν : E3 =>
          dScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
            (divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
              (fun k => 𝓕 (u k : E3 → ℂ) ν)) i) := by
        fin_cases i <;> (unfold dScatCurved; dsimp only; fun_prop)
      unfold scatGaugeOpSym
      exact (Complex.continuous_ofReal.comp
        (continuous_const.div ((Real.continuous_sqrt.comp
          (((hzc.norm.pow 2).add (by fun_prop)).add (by fun_prop))).pow 3) hRne)).mul hd
    have h6 : Continuous (fun ν : E3 => normSq6 (fun i =>
        𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
          scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i)) := by
      unfold normSq6
      exact ((((((hFi 0).add (hGi 0)).norm.pow 2).add (((hFi 1).add (hGi 1)).norm.pow 2)).add
        (((hFi 2).add (hGi 2)).norm.pow 2)).add (((hFi 3).add (hGi 3)).norm.pow 2)).add
        (((hFi 4).add (hGi 4)).norm.pow 2) |>.add (((hFi 5).add (hGi 5)).norm.pow 2)
    exact (by fun_prop : Continuous fun ν : E3 =>
      F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2).mul h6
  have hpt : ∀ ν : E3,
      c ^ 2 * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) ≤
        (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
          normSq6 (fun i =>
            𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
              scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
                (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i) ∧
      (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
          normSq6 (fun i =>
            𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
              scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
                (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i) ≤
        C ^ 2 * normSq6 (fun i => 𝓕 (u i : E3 → ℂ) ν) := by
    intro ν
    have hF_eq : (fun i =>
        𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
          scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
            (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i) =
        scatFullOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
          (scatChiWeight F S χ) (fun k => 𝓕 (u k : E3 → ℂ) ν) := by
      ext i
      unfold scatFullOpSym
      rw [fourier_frozenNormalOp hF hκmin hS hbend hχ_cont u i ν]
    rw [hF_eq]
    set R2 := F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2
    have hR2_pos : 0 < R2 := by positivity
    have h1 := hlo a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend
      (fun k => 𝓕 (u k : E3 → ℂ) ν)
    have h2 := hhi a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2) hbend
      (fun k => 𝓕 (u k : E3 → ℂ) ν)
    rw [div_pow, Real.sq_sqrt hR2_pos.le] at h1 h2
    constructor
    · have hm := mul_le_mul_of_nonneg_left h1 hR2_pos.le
      have hc1 : R2 * (c ^ 2 / R2 * normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν)) =
          c ^ 2 * normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν) := by field_simp [hR2_pos.ne']
      linarith
    · have hm := mul_le_mul_of_nonneg_left h2 hR2_pos.le
      have hc2 : R2 * (C ^ 2 / R2 * normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν)) =
          C ^ 2 * normSq6 (fun k => 𝓕 (u k : E3 → ℂ) ν) := by field_simp [hR2_pos.ne']
      linarith
  have hint_mid : Integrable (fun ν : E3 =>
      (F ^ 2 + (2 * Real.pi * ν 0) ^ 2 + (2 * Real.pi * ν 1) ^ 2 + (2 * Real.pi * ν 2) ^ 2) *
        normSq6 (fun i =>
          𝓕 (frozenNormalOp F a₁ a₂ b S χ (fun k => u k) i) ν +
            scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
              (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) i)) :=
    ((integrable_normSq6_fourier_local u).const_mul (C ^ 2)).mono' hcont_mid.aestronglyMeasurable
      (.of_forall fun ν => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (normSq6_nonneg _))]
        exact (hpt ν).2)
  exact ⟨integral_mono ((integrable_normSq6_fourier_local u).const_mul (c ^ 2)) hint_mid
      fun ν => (hpt ν).1,
    integral_mono hint_mid ((integrable_normSq6_fourier_local u).const_mul (C ^ 2))
      fun ν => (hpt ν).2⟩

/-- **Solenoidal `L² ↔ H¹_F` Equivalence for `N_frozen`**:
for any solenoidal Schwartz symmetric 2-tensor (`div_F^{curv} u = 0`),
`c² ‖u‖²_{L²} ≤ ‖N_frozen u‖²_{H¹_F} ≤ C² ‖u‖²_{L²}` uniformly across all anisotropic
strictly convex bends. -/
theorem frozenNormalOp_solenoidal_equiv
    {F κ_min κ_max S : ℝ} (hF : 0 < F) (hκmin : 0 < κ_min) (hκle : κ_min ≤ κ_max) (hS : 0 < S)
    {χ : ℝ → ℝ} (hχ_cont : Continuous χ) (hχ_pos : 0 < ∫ lam in (-S)..S, χ lam ^ 2) :
    ∃ c > 0, ∃ C > 0, ∀ (a₁ a₂ b : ℝ),
      (∀ θ : ℝ, κ_min ≤ bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ∧
        bendForm a₁ a₂ b (Real.cos θ) (Real.sin θ) ≤ κ_max) →
      ∀ u : Fin 6 → 𝓢(E3, ℂ),
        (∀ (j : Fin 3) (x : E3), divScatCurvedOp F a₁ a₂ b (fun i => u i) j x = 0) →
        c ^ 2 * l2NormSq6 (fun i => u i) ≤
          h1SobolevNormSq6 F (frozenNormalOp F a₁ a₂ b S χ (fun i => u i)) ∧
        h1SobolevNormSq6 F (frozenNormalOp F a₁ a₂ b S χ (fun i => u i)) ≤
          C ^ 2 * l2NormSq6 (fun i => u i) := by
  obtain ⟨c, hc, C, hC, hfull⟩ := frozenFullOp_l2_h1_equiv hF hκmin hκle hS hχ_cont hχ_pos
  refine ⟨c, hc, C, hC, fun a₁ a₂ b hbend u hdiv => ?_⟩
  have hG0 : ∀ (ν : E3) (i : Fin 6),
      scatGaugeOpSym F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1) (2 * Real.pi * ν 2)
        (fun k => 𝓕 (u k : E3 → ℂ) ν) i = 0 := by
    intro ν i
    have hdivF : divScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
        (2 * Real.pi * ν 2) (fun k => 𝓕 (u k : E3 → ℂ) ν) = 0 := by
      ext j
      rw [← fourier_divScatCurvedOp F a₁ a₂ b u j ν]
      have hz : divScatCurvedOp F a₁ a₂ b (fun i => u i) j = 0 := funext (hdiv j)
      rw [hz, Real.fourier_eq]
      simp
    unfold scatGaugeOpSym
    rw [hdivF]
    have hd0 : dScatCurved F a₁ a₂ b (2 * Real.pi * ν 0) (2 * Real.pi * ν 1)
        (2 * Real.pi * ν 2) 0 i = 0 := by
      fin_cases i <;> (unfold dScatCurved; dsimp only; simp)
    rw [hd0, mul_zero]
  have h := hfull a₁ a₂ b hbend u
  simpa only [hG0, add_zero, h1SobolevNormSq6] using h

end MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D



