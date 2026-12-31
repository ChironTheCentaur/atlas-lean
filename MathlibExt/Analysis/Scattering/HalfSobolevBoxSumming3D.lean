/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D

/-!
# Summing the `H^{-1/2}_λ` norm over a partition of unity (BR-11d-3)

For a `C¹` partition `∑ⱼ χⱼ² = 1` (on the support of `f`, with `∑ⱼ χⱼ² ≤ 1` everywhere) and
`gⱼ = χⱼ f`,

  `∫ |𝓕 f|² / √(λ + π²|ξ|²) ≤ (1 + G / (2√λ))² ∑ⱼ ∫ |𝓕 gⱼ|² / √(λ + π²|ξ|²)`

whenever `∑ⱼ ‖Dχⱼ(x)‖² ≤ G²` for all `x`. The constant does not depend on the number of pieces.
This is the direction "global ≤ constant · sum of local pieces"; the only loss is the factor
`(1 + G / (2√λ))²`, which tends to `1` as `λ → ∞`.

The statement is translation-invariant and carries no scaling. In BR-11d-3 it is applied with
`N` the `H^{-1/2}_λ` form in the global cap chart of #1589 (one frame for the whole cap; see
"Global chart (binding for R1, R2, R5)" in herglotz-d1/br12c2-step2/FROZEN_CURVED_R1_HANDOFF.md),
where #1597's grid partition with side `M` has `G = √27 C_ρ / M`, so
`Cov = (1 + G/(2√λ))² = (1 + O(1/(M√λ)))²`, at most `4` once `G ≤ 2√λ`.

## Main results

* `negNorm_le_sum`: the same inequality for the `H⁻¹_μ` norm `∫ |𝓕 f|² / (μ + π²|ξ|²)`, every
  `μ > 0`, with constant `(1 + G / (2√μ))²`. Proof by duality: `w = (μ - Δ/4)⁻¹ f` is Schwartz,
  `∫ f̄ w = ‖f‖²_{H⁻¹_μ}` (Plancherel), `∫ f̄ w = ∑ⱼ ∫ ḡⱼ (χⱼ w)` (uses `∑ χⱼ² = 1` on
  `supp f`), each pairing is bounded by one integration by parts against the Schwartz
  `uⱼ = (μ - Δ/4)⁻¹ gⱼ` (`re_pair_le`), and `∑ⱼ ‖χⱼ w‖²_{H¹_μ} ≤ (1 + G/(2√μ))² ‖w‖²_{H¹_μ}`
  pointwise (`loc_pt`, Leibniz plus Young).
* `inv_halfWeight_eq`, `integral_div_halfWeight_le`: subordination
  `1/√a = (1/π) ∫_ℝ (a + s²)⁻¹ ds` and Tonelli, so an `H⁻¹_{λ+s²}` comparison for every `s`
  gives the `H^{-1/2}_λ` comparison.
* `HalfSobolevSumming`, `halfSobolevSumming_of`: the statement agreed for BR-11d-3 for
  Schwartz data, with `Cov = sumConst λ L G = (1 + G / (2√λ))²`.
* `HalfSobolevSummingL2`, `halfSobolevSummingL2_of` (headline): the same for `f, gⱼ ∈ L²`, with
  `gⱼ = χⱼ f` a.e., `∑ χⱼ² = 1` a.e. on `{f ≠ 0}` and the norm through the `L²` Fourier
  transform. Proved by density of Schwartz functions in `L²` (`re_inner_le_L2`,
  `negNormL2_le_sum`); this is the class #1597 uses (bounded, compactly supported data).

## Scope

* The Lipschitz hypothesis `hL` (and `hL0`) of the agreed statement is not used: the constant
  depends only on `G` and `λ`. It is kept so the statement matches the one agreed.
* `∑ⱼ χⱼ² ≤ 1` everywhere is a hypothesis (`hχ1`); without it the inequality fails.
* `χⱼ` need only be `C¹` in the sense of `HasFDerivAt` everywhere, with measurable `χⱼ` and
  `x ↦ Dχⱼ(x) v`; no smoothness or compact support is assumed.
* In the Schwartz version `HalfSobolevSumming` the data `gⱼ = χⱼ f` must themselves be Schwartz,
  which for a merely `C¹` partition usually fails, so that version in effect needs smooth `χⱼ`.
  The `L²` version `HalfSobolevSummingL2` has no such restriction.
* The mathematics is classical (localization of Sobolev norms, Fourier subordination); no
  novelty is claimed.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer 1985,
  §18.1 (localization in Sobolev spaces).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform ComplexConjugate

/-- Standard basis vector `eₖ`. -/
noncomputable abbrev ej (k : Fin 3) : E3 := EuclideanSpace.single k 1

/-- The `H⁻¹_μ` symbol `(μ + π²|ξ|²)⁻¹`. -/
noncomputable def resSym (μ : ℝ) (ξ : E3) : ℝ := (μ + π ^ 2 * ‖ξ‖ ^ 2)⁻¹

theorem resSym_hasTemperateGrowth {μ : ℝ} (hμ : 0 < μ) : (resSym μ).HasTemperateGrowth := by
  have h1 := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E3 (-1)).comp
    ((π / √μ) • ContinuousLinearMap.id ℝ E3).hasTemperateGrowth
  have h2 := (Function.HasTemperateGrowth.const (μ⁻¹ : ℝ)).mul h1
  convert h2 using 1
  ext ξ
  simp only [resSym, Function.comp, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    norm_smul, Pi.mul_apply, Real.rpow_neg_one]
  have hs : 0 < √μ := Real.sqrt_pos.2 hμ
  rw [Real.norm_eq_abs, abs_of_pos (div_pos pi_pos hs), mul_pow, div_pow, Real.sq_sqrt hμ.le]
  field_simp

theorem resSym_pos {μ : ℝ} (hμ : 0 < μ) (ξ : E3) : 0 < resSym μ ξ := by
  unfold resSym; positivity

theorem resSym_mul {μ : ℝ} (hμ : 0 < μ) (ξ : E3) : resSym μ ξ * (μ + π ^ 2 * ‖ξ‖ ^ 2) = 1 := by
  unfold resSym; field_simp

/-- The resolvent `(μ - Δ/4)⁻¹` on Schwartz functions, as a Fourier multiplier. -/
noncomputable def res (μ : ℝ) (f : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ) := fourierMultiplierCLM ℂ (resSym μ) f

/-- `𝓕 ((μ - Δ/4)⁻¹ f) = (μ + π²|ξ|²)⁻¹ 𝓕 f`. -/
theorem fourier_res {μ : ℝ} (hμ : 0 < μ) (f : 𝓢(E3, ℂ)) (ξ : E3) :
    𝓕 (res μ f) ξ = (resSym μ ξ : ℂ) * 𝓕 f ξ := by
  rw [res, fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    smulLeftCLM_apply_apply (resSym_hasTemperateGrowth hμ), Complex.real_smul]

theorem sum_inner_ej_sq (ξ : E3) : ‖ξ‖ ^ 2 = ∑ k : Fin 3, inner ℝ ξ (ej k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  congr 1; ext k
  simp [ej, EuclideanSpace.inner_single_right]

theorem fourier_lineDeriv_apply (u : 𝓢(E3, ℂ)) (m ξ : E3) :
    𝓕 (∂_{m} u) ξ = (2 * π * Complex.I) * (inner ℝ ξ m : ℂ) * 𝓕 u ξ := by
  rw [fourier_lineDerivOp_eq, smul_apply,
    smulLeftCLM_apply_apply (by fun_prop), Complex.real_smul, smul_eq_mul]; ring

theorem integrable_norm_sq (u : 𝓢(E3, ℂ)) : Integrable fun x => ‖u x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm u.continuous.aestronglyMeasurable).1 (u.memLp 2)

/-- `H⁻¹_μ` energy of `f` on the Fourier side. -/
noncomputable def negNorm (μ : ℝ) (f : 𝓢(E3, ℂ)) : ℝ := ∫ ξ, ‖𝓕 f ξ‖ ^ 2 * resSym μ ξ

/-- `H¹_μ` energy density. -/
noncomputable def energy (μ : ℝ) (u : E3 → ℂ) (du : Fin 3 → E3 → ℂ) (x : E3) : ℝ :=
  μ * ‖u x‖ ^ 2 + (1 / 4) * ∑ k, ‖du k x‖ ^ 2

theorem fourier_energy {μ : ℝ} (hμ : 0 < μ) (f : 𝓢(E3, ℂ)) (ξ : E3) :
    μ * ‖𝓕 (res μ f) ξ‖ ^ 2 + (1 / 4) * ∑ k, ‖𝓕 (∂_{ej k} (res μ f)) ξ‖ ^ 2 =
      ‖𝓕 f ξ‖ ^ 2 * resSym μ ξ := by
  simp only [fourier_lineDeriv_apply, fourier_res hμ, norm_mul, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs, Complex.norm_ofNat]
  have hr := resSym_mul hμ ξ
  have hp := resSym_pos hμ ξ
  rw [abs_of_pos hp, abs_of_pos pi_pos]
  simp only [mul_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← sum_inner_ej_sq]
  have : ‖𝓕 f ξ‖ ^ 2 * resSym μ ξ = ‖𝓕 f ξ‖ ^ 2 * resSym μ ξ *
    (resSym μ ξ * (μ + π ^ 2 * ‖ξ‖ ^ 2)) := by rw [hr, mul_one]
  rw [this]; ring

/-- **Plancherel**: `‖(μ - Δ/4)⁻¹ f‖²_{H¹_μ} = ‖f‖²_{H⁻¹_μ}`. -/
theorem integral_energy_res {μ : ℝ} (hμ : 0 < μ) (f : 𝓢(E3, ℂ)) :
    ∫ x, energy μ (res μ f) (fun k y => (∂_{ej k} (res μ f) : 𝓢(E3, ℂ)) y) x = negNorm μ f := by
  unfold energy negNorm
  rw [integral_add ((integrable_norm_sq _).const_mul _)
      ((integrable_finsetSum _ fun k _ => integrable_norm_sq _).const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => integrable_norm_sq _]
  have hk : ∀ k, ∫ x, ‖(∂_{ej k} (res μ f) : 𝓢(E3, ℂ)) x‖ ^ 2 =
      ∫ ξ, ‖𝓕 (∂_{ej k} (res μ f)) ξ‖ ^ 2 := fun k => (integral_norm_sq_fourier _).symm
  simp_rw [hk]
  rw [← integral_norm_sq_fourier (res μ f)]
  rw [← integral_finsetSum _ fun k _ => integrable_norm_sq _, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((integrable_norm_sq _).const_mul _)
      ((integrable_finsetSum _ fun k _ => integrable_norm_sq _).const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => fourier_energy hμ f ξ)

/-- **Plancherel**: `∫ f̄ · (μ - Δ/4)⁻¹ f = ‖f‖²_{H⁻¹_μ}`. -/
theorem integral_conj_mul_res {μ : ℝ} (hμ : 0 < μ) (f : 𝓢(E3, ℂ)) :
    ∫ x, conj (f x) * res μ f x = (negNorm μ f : ℂ) := by
  have h := integral_inner_fourier_fourier f (res μ f)
  simp only [RCLike.inner_apply, fourier_res hμ] at h
  simp_rw [mul_comm (conj (f _))]
  rw [← h, negNorm, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only []
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']; ring


/-- `g = (μ - Δ/4) u` for `u = (μ - Δ/4)⁻¹ g`, with `Δ = ∑ₖ ∂ₖ∂ₖ`. -/
theorem res_eq {μ : ℝ} (hμ : 0 < μ) (g : 𝓢(E3, ℂ)) (x : E3) :
    g x = (μ : ℂ) * res μ g x -
      (1 / 4 : ℂ) * ∑ k, (∂_{ej k} (∂_{ej k} (res μ g)) : 𝓢(E3, ℂ)) x := by
  set S : 𝓢(E3, ℂ) := (μ : ℂ) • res μ g - (1 / 4 : ℂ) • ∑ k, ∂_{ej k} (∂_{ej k} (res μ g))
  have hF : 𝓕 S = 𝓕 g := by
    ext ξ
    simp only [S, FourierTransform.fourier_sub, FourierTransform.fourier_smul,
      FourierTransform.fourier_sum, sub_apply, smul_apply, sum_apply, smul_eq_mul,
      fourier_lineDeriv_apply, fourier_res hμ]
    have hr := resSym_mul hμ ξ
    have hsum : ∑ k : Fin 3, 2 * π * Complex.I * (inner ℝ ξ (ej k) : ℂ) *
        (2 * π * Complex.I * (inner ℝ ξ (ej k) : ℂ) * ((resSym μ ξ : ℂ) * 𝓕 g ξ)) =
        -(4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) * ((resSym μ ξ : ℂ) * 𝓕 g ξ) := by
      rw [sum_inner_ej_sq]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsum]
    have hr' : (resSym μ ξ : ℂ) * ((μ : ℂ) + (π : ℂ) ^ 2 * ((‖ξ‖ : ℝ) : ℂ) ^ 2) = 1 := by
      exact_mod_cast hr
    push_cast
    linear_combination (𝓕 g ξ) * hr'
  have h1 : 𝓕⁻ (𝓕 S) = S := FourierTransform.fourierInv_fourier_eq S
  have h2 : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
  have : S = g := by rw [← h1, hF, h2]
  calc g x = S x := by rw [this]
    _ = _ := by simp [S, sum_apply]

/-- The `ℝ`-bilinear pairing `(a, b) ↦ conj a * b`. -/
noncomputable def conjMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

@[simp] theorem conjMul_apply (a b : ℂ) : conjMul a b = conj a * b := by
  simp [conjMul]

theorem integrable_conj_mul {a b : E3 → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable fun x => conj (a x) * b x :=
  (ha.star).integrable_mul hb

/-- One integration by parts against a Schwartz function. -/
theorem ibp (u : 𝓢(E3, ℂ)) (m : E3) {v dv : E3 → ℂ} (hv : MemLp v 2) (hdv : MemLp dv 2)
    (hd : ∀ x, HasLineDerivAt ℝ v (dv x) x m) :
    ∫ x, conj ((∂_{m} u : 𝓢(E3, ℂ)) x) * dv x =
      -∫ x, conj ((∂_{m} (∂_{m} u) : 𝓢(E3, ℂ)) x) * v x := by
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := conjMul) (v := m)
    (f := fun x => (∂_{m} u : 𝓢(E3, ℂ)) x) (f' := fun x => (∂_{m} (∂_{m} u) : 𝓢(E3, ℂ)) x)
    (g := v) (g' := dv)
    (by simpa using integrable_conj_mul ((∂_{m} (∂_{m} u)).memLp 2) hv)
    (by simpa using integrable_conj_mul ((∂_{m} u).memLp 2) hdv)
    (by simpa using integrable_conj_mul ((∂_{m} u).memLp 2) hv)
    (fun x _ => by
      rw [SchwartzMap.lineDerivOp_apply]
      exact ((∂_{m} u).differentiable x).lineDifferentiableAt.hasLineDerivAt)
    (fun x _ => hd x)
  simpa using key

theorem amgm (a b s : ℝ) (hs : 0 < s) : a * b ≤ s / 2 * a ^ 2 + 1 / (2 * s) * b ^ 2 := by
  have h : 0 ≤ (s * a - b) ^ 2 := sq_nonneg _
  have : a * b = (s * a * b) / s := by field_simp
  rw [this, div_le_iff₀ hs]
  have e : (s / 2 * a ^ 2 + 1 / (2 * s) * b ^ 2) * s = (s ^ 2 * a ^ 2 + b ^ 2) / 2 := by
    field_simp
  rw [e]; nlinarith


/-- Pointwise bound on the pairing density. -/
theorem pair_pt (μ s : ℝ) (hμ : 0 < μ) (hs : 0 < s) (a b : ℂ) (c d : Fin 3 → ℂ) :
    ((μ : ℂ) * (conj a * b) + (1 / 4 : ℂ) * ∑ k, conj (c k) * d k).re ≤
      s / 2 * (μ * ‖a‖ ^ 2 + 1 / 4 * ∑ k, ‖c k‖ ^ 2) +
        1 / (2 * s) * (μ * ‖b‖ ^ 2 + 1 / 4 * ∑ k, ‖d k‖ ^ 2) := by
  have h1 : ((μ : ℂ) * (conj a * b)).re ≤ μ * (‖a‖ * ‖b‖) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  have h2 : ((1 / 4 : ℂ) * ∑ k, conj (c k) * d k).re ≤ 1 / 4 * ∑ k, ‖c k‖ * ‖d k‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [this]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h3 := amgm ‖a‖ ‖b‖ s hs
  have h4 : ∑ k, ‖c k‖ * ‖d k‖ ≤ ∑ k, (s / 2 * ‖c k‖ ^ 2 + 1 / (2 * s) * ‖d k‖ ^ 2) :=
    Finset.sum_le_sum fun k _ => amgm _ _ s hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
  rw [Complex.add_re]
  nlinarith

/-- **Duality step**: if `g = μ u - ¼ Δ u` with `u` Schwartz, then for every `v` in `H¹` (given
with its partial derivatives `dv k`), `Re ∫ conj g · v ≤ (s/2) E_μ(u) + (1/(2s)) E_μ(v)`. -/
theorem re_pair_le {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) (u g : 𝓢(E3, ℂ))
    (hg : ∀ x, g x = (μ : ℂ) * u x -
      (1 / 4 : ℂ) * ∑ k, (∂_{ej k} (∂_{ej k} u) : 𝓢(E3, ℂ)) x)
    {v : E3 → ℂ} {dv : Fin 3 → E3 → ℂ} (hv : MemLp v 2) (hdv : ∀ k, MemLp (dv k) 2)
    (hd : ∀ k x, HasLineDerivAt ℝ v (dv k x) x (ej k)) :
    (∫ x, conj (g x) * v x).re ≤
      s / 2 * (∫ x, energy μ u (fun k y => (∂_{ej k} u : 𝓢(E3, ℂ)) y) x) +
        1 / (2 * s) * ∫ x, energy μ v dv x := by
  have iU := integrable_conj_mul (u.memLp 2) hv
  have iD : ∀ k, Integrable fun x => conj ((∂_{ej k} (∂_{ej k} u) : 𝓢(E3, ℂ)) x) * v x :=
    fun k => integrable_conj_mul ((∂_{ej k} (∂_{ej k} u)).memLp 2) hv
  have iC : ∀ k, Integrable fun x => conj ((∂_{ej k} u : 𝓢(E3, ℂ)) x) * dv k x :=
    fun k => integrable_conj_mul ((∂_{ej k} u).memLp 2) (hdv k)
  have hsplit : ∫ x, conj (g x) * v x = ∫ x, ((μ : ℂ) * (conj (u x) * v x) +
      (1 / 4 : ℂ) * ∑ k, conj ((∂_{ej k} u : 𝓢(E3, ℂ)) x) * dv k x) := by
    have e1 : ∫ x, conj (g x) * v x = ∫ x, ((μ : ℂ) * (conj (u x) * v x) -
        (1 / 4 : ℂ) * ∑ k, conj ((∂_{ej k} (∂_{ej k} u) : 𝓢(E3, ℂ)) x) * v x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hc4 : conj (1 / 4 : ℂ) = 1 / 4 := by rw [map_div₀, map_one, map_ofNat]
      simp only [hg x, map_sub, map_mul, map_sum, Complex.conj_ofReal, hc4]
      rw [← Finset.sum_mul]; ring
    rw [e1, integral_sub (iU.const_mul _) ((integrable_finsetSum _ fun k _ => iD k).const_mul _),
      integral_add (iU.const_mul _) ((integrable_finsetSum _ fun k _ => iC k).const_mul _)]
    simp only [integral_const_mul]
    rw [integral_finsetSum _ fun k _ => iD k, integral_finsetSum _ fun k _ => iC k]
    simp_rw [fun k => ibp u (ej k) hv (hdv k) (hd k)]
    rw [Finset.sum_neg_distrib, mul_neg, ← sub_eq_add_neg]
  have iEu : Integrable (energy μ u (fun k y => (∂_{ej k} u : 𝓢(E3, ℂ)) y)) :=
    ((integrable_norm_sq u).const_mul _).add
      ((integrable_finsetSum _ fun k _ => integrable_norm_sq _).const_mul _)
  have iEv : Integrable (energy μ v dv) :=
    (((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv).const_mul _).add
      ((integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq_norm (hdv k).aestronglyMeasurable).1 (hdv k)).const_mul _)
  have iP : Integrable fun x => ((μ : ℂ) * (conj (u x) * v x) +
      (1 / 4 : ℂ) * ∑ k, conj ((∂_{ej k} u : 𝓢(E3, ℂ)) x) * dv k x) :=
    (iU.const_mul _).add ((integrable_finsetSum _ fun k _ => iC k).const_mul _)
  have hre := (integral_re iP).symm
  simp only [RCLike.re_to_complex] at hre
  rw [hsplit, hre]
  have hm : ∫ x, ((μ : ℂ) * (conj (u x) * v x) +
      (1 / 4 : ℂ) * ∑ k, conj ((∂_{ej k} u : 𝓢(E3, ℂ)) x) * dv k x).re ≤
      ∫ x, (s / 2 * energy μ u (fun k y => (∂_{ej k} u : 𝓢(E3, ℂ)) y) x +
        1 / (2 * s) * energy μ v dv x) :=
    integral_mono iP.re ((iEu.const_mul (s / 2)).add (iEv.const_mul (1 / (2 * s))))
      fun x => pair_pt μ s hμ hs _ _ _ _
  rw [integral_add (iEu.const_mul _) (iEv.const_mul _), integral_const_mul,
    integral_const_mul] at hm
  exact hm


/-- `∑ₖ L(eₖ)² = ‖L‖²` for a functional on `ℝ³` (Riesz). -/
theorem sum_sq_apply_ej (L : E3 →L[ℝ] ℝ) : ∑ k, L (ej k) ^ 2 = ‖L‖ ^ 2 := by
  set a := (InnerProductSpace.toDual ℝ E3).symm L
  have ha : ∀ x, L x = inner ℝ a x := fun x => (InnerProductSpace.toDual_symm_apply).symm
  have hn : ‖a‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  simp_rw [ha, ← hn, sum_inner_ej_sq a]

theorem abs_apply_ej_le (L : E3 →L[ℝ] ℝ) (k : Fin 3) : |L (ej k)| ≤ ‖L‖ := by
  have := L.le_opNorm (ej k)
  have h1 : ‖ej k‖ = 1 := by simp [ej]
  rwa [h1, mul_one, Real.norm_eq_abs] at this

/-- Per-term Young inequality, with the convention `1 / 0 = 0` covered by `c = 0 → a = 0`. -/
theorem norm_add_sq_le (a b : ℂ) {c : ℝ} (hc : 0 ≤ c) (ha : c = 0 → a = 0) :
    ‖a + b‖ ^ 2 ≤ (1 + c) * ‖b‖ ^ 2 + (1 + 1 / c) * ‖a‖ ^ 2 := by
  rcases hc.eq_or_lt with h | h
  · subst h; rw [ha rfl]; simp
  · have h1 := norm_add_le a b
    have h2 : 2 * (‖a‖ * ‖b‖) ≤ c * ‖b‖ ^ 2 + 1 / c * ‖a‖ ^ 2 := by
      have := amgm ‖b‖ ‖a‖ c h
      have e : 1 / (2 * c) = (1 / c) / 2 := by field_simp
      rw [e] at this; nlinarith
    have h3 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
      gcongr
    nlinarith

/-- Localization constant `(1 + G / (2√λ))²`; it does not depend on `L`. -/
noncomputable def sumConst (lam _L G : ℝ) : ℝ := (1 + G / (2 * √lam)) ^ 2

/-- **Pointwise `H¹_μ` localization.** -/
theorem loc_pt {ι : Type*} [Fintype ι] {μ G : ℝ} (hμ : 0 < μ) (hG0 : 0 ≤ G) (c : ι → ℝ)
    (L : ι → E3 →L[ℝ] ℝ) (W : ℂ) (D : Fin 3 → ℂ) (h1 : ∑ j, c j ^ 2 ≤ 1)
    (h2 : ∑ j, ‖L j‖ ^ 2 ≤ G ^ 2) :
    ∑ j, (μ * ‖(c j : ℂ) * W‖ ^ 2 + 1 / 4 * ∑ k, ‖(L j (ej k) : ℂ) * W + (c j : ℂ) * D k‖ ^ 2) ≤
      (1 + G / (2 * √μ)) ^ 2 * (μ * ‖W‖ ^ 2 + 1 / 4 * ∑ k, ‖D k‖ ^ 2) := by
  set e := G / (2 * √μ) with he
  have hs : 0 < √μ := Real.sqrt_pos.2 hμ
  have he0 : 0 ≤ e := by positivity
  have hLe : e = 0 → ∀ j k, L j (ej k) = 0 := by
    intro h0 j k
    have hG : G = 0 := by
      rw [he, div_eq_zero_iff] at h0; rcases h0 with h0 | h0
      · exact h0
      · exact absurd h0 (by positivity)
    have hj : ‖L j‖ ^ 2 ≤ 0 := by
      calc ‖L j‖ ^ 2 ≤ ∑ i, ‖L i‖ ^ 2 :=
            Finset.single_le_sum (f := fun i => ‖L i‖ ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ j)
        _ ≤ G ^ 2 := h2
        _ = 0 := by rw [hG]; ring
    have : ‖L j‖ = 0 := by nlinarith [norm_nonneg (L j)]
    have := abs_apply_ej_le (L j) k
    rw [‹‖L j‖ = 0›] at this
    exact abs_nonpos_iff.1 this
  set P := ∑ k, ‖D k‖ ^ 2
  set Q := ‖W‖ ^ 2
  have hterm : ∀ j k, ‖(L j (ej k) : ℂ) * W + (c j : ℂ) * D k‖ ^ 2 ≤
      (1 + e) * (c j ^ 2 * ‖D k‖ ^ 2) + (1 + 1 / e) * (L j (ej k) ^ 2 * Q) := by
    intro j k
    have := norm_add_sq_le ((L j (ej k) : ℂ) * W) ((c j : ℂ) * D k) he0
      (fun h0 => by rw [hLe h0 j k]; simp)
    simpa [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Q] using this
  have hsumk : ∀ j, ∑ k, ‖(L j (ej k) : ℂ) * W + (c j : ℂ) * D k‖ ^ 2 ≤
      (1 + e) * (c j ^ 2 * P) + (1 + 1 / e) * (‖L j‖ ^ 2 * Q) := by
    intro j
    refine (Finset.sum_le_sum fun k _ => hterm j k).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_sq_apply_ej]
  have hW : ∀ j, ‖(c j : ℂ) * W‖ ^ 2 = c j ^ 2 * Q := fun j => by
    simp [mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Q]
  have hS : ∑ j, (μ * ‖(c j : ℂ) * W‖ ^ 2 +
      1 / 4 * ∑ k, ‖(L j (ej k) : ℂ) * W + (c j : ℂ) * D k‖ ^ 2) ≤
      ∑ j, (μ * (c j ^ 2 * Q) + 1 / 4 * ((1 + e) * (c j ^ 2 * P) +
        (1 + 1 / e) * (‖L j‖ ^ 2 * Q))) :=
    Finset.sum_le_sum fun j _ => by
      rw [hW]; gcongr; exact hsumk j
  refine hS.trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hQ : 0 ≤ Q := sq_nonneg _
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc1 := mul_le_mul_of_nonneg_right h1 hQ
  have hc2 := mul_le_mul_of_nonneg_right h1 hP
  have hc3 := mul_le_mul_of_nonneg_right h2 hQ
  have hinv : 0 ≤ 1 / e := by positivity
  have key : 1 / e * G ^ 2 = 2 * G * √μ := by
    rcases hG0.eq_or_lt with h | h
    · subst h; simp
    · rw [he]; field_simp
  have hsq : e ^ 2 * μ = G ^ 2 / 4 := by
    rw [he, div_pow, mul_pow, Real.sq_sqrt hμ.le]; field_simp; ring
  have hlin : e * μ = G * √μ / 2 := by
    rw [he]; field_simp; rw [Real.sq_sqrt hμ.le]
  have hGs : 0 ≤ G * √μ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hc3 (by positivity : (0:ℝ) ≤ 1 + 1 / e),
    mul_le_mul_of_nonneg_left hc2 (by positivity : (0:ℝ) ≤ 1 + e)]


section Summing

variable {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ} {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {G : ℝ}

/-- `χ_j w`. -/
noncomputable def cutV (χ : ι → E3 → ℝ) (w : E3 → ℂ) (j : ι) (x : E3) : ℂ := (χ j x : ℂ) * w x

/-- Partial derivatives of `χ_j w`. -/
noncomputable def cutD (χ : ι → E3 → ℝ) (χ' : ι → E3 → (E3 →L[ℝ] ℝ)) (w : 𝓢(E3, ℂ)) (j : ι)
    (k : Fin 3) (x : E3) : ℂ :=
  (χ' j x (ej k) : ℂ) * w x + (χ j x : ℂ) * (∂_{ej k} w : 𝓢(E3, ℂ)) x

omit [Fintype ι] in
theorem hasLineDerivAt_cutV (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x) (w : 𝓢(E3, ℂ)) (j : ι)
    (k : Fin 3) (x : E3) : HasLineDerivAt ℝ (cutV χ w j) (cutD χ χ' w j k x) x (ej k) := by
  have h1 : HasLineDerivAt ℝ (fun y => (χ j y : ℂ)) (χ' j x (ej k) : ℂ) x (ej k) :=
    ((hχd j x).hasLineDerivAt (ej k)).ofReal_comp
  have h2 : HasLineDerivAt ℝ w ((∂_{ej k} w : 𝓢(E3, ℂ)) x) x (ej k) := by
    rw [SchwartzMap.lineDerivOp_apply]
    exact (w.differentiable x).lineDifferentiableAt.hasLineDerivAt
  have h3 := HasDerivAt.mul h1 h2
  simp only [zero_smul, add_zero] at h3
  exact h3

theorem abs_le_one_of_sum (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1) (j : ι) (x : E3) : |χ j x| ≤ 1 := by
  have : χ j x ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun i => χ i x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (hχ1 x)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem norm_le_of_sum (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (hG0 : 0 ≤ G) (j : ι) (x : E3) :
    ‖χ' j x‖ ≤ G := by
  have : ‖χ' j x‖ ^ 2 ≤ G ^ 2 := (Finset.single_le_sum (f := fun i => ‖χ' i x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (hG x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hG0 two_ne_zero).1 this

theorem memLp_cutV (hχm : ∀ j, Measurable (χ j)) (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1)
    (w : 𝓢(E3, ℂ)) (j : ι) : MemLp (cutV χ w j) 2 := by
  have hm : AEStronglyMeasurable (cutV χ w j) :=
    (Complex.measurable_ofReal.comp (hχm j)).aestronglyMeasurable.mul
      w.continuous.aestronglyMeasurable
  exact (w.memLp 2).of_le hm
    (Filter.Eventually.of_forall fun x => by
      simp only [cutV, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le_one_of_sum hχ1 j x))

theorem memLp_cutD (hχm : ∀ j, Measurable (χ j)) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (hG0 : 0 ≤ G) (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1)
    (w : 𝓢(E3, ℂ)) (j : ι) (k : Fin 3) : MemLp (cutD χ χ' w j k) 2 := by
  have hb : MemLp (fun x => G * ‖w x‖ + ‖(∂_{ej k} w : 𝓢(E3, ℂ)) x‖) 2 :=
    ((w.memLp 2).norm.const_mul G).add ((∂_{ej k} w).memLp 2).norm
  have hm : AEStronglyMeasurable (cutD χ χ' w j k) :=
    ((Complex.measurable_ofReal.comp (hχ'm j (ej k))).aestronglyMeasurable.mul
      w.continuous.aestronglyMeasurable).add
      ((Complex.measurable_ofReal.comp (hχm j)).aestronglyMeasurable.mul
      (∂_{ej k} w).continuous.aestronglyMeasurable)
  refine hb.of_le hm (Filter.Eventually.of_forall fun x => ?_)
  have e1 : |χ' j x (ej k)| ≤ G := (abs_apply_ej_le _ k).trans (norm_le_of_sum hG hG0 j x)
  have e2 := abs_le_one_of_sum hχ1 j x
  simp only [cutD, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) e2

/-- **`H⁻¹_μ` summing step.** -/
theorem negNorm_le_sum (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχm : ∀ j, Measurable (χ j)) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (hG0 : 0 ≤ G) (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) (f : 𝓢(E3, ℂ)) (g : ι → 𝓢(E3, ℂ))
    (hf : ∀ x, f x ≠ 0 → ∑ j, χ j x ^ 2 = 1) (hg : ∀ j x, g j x = (χ j x : ℂ) * f x) :
    negNorm μ f ≤ (1 + G / (2 * √μ)) ^ 2 * ∑ j, negNorm μ (g j) := by
  set C := (1 + G / (2 * √μ)) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  set w := res μ f
  have iV : ∀ j, MemLp (cutV χ w j) 2 := memLp_cutV hχm hχ1 w
  have iD : ∀ j k, MemLp (cutD χ χ' w j k) 2 := memLp_cutD hχm hχ'm hG0 hG hχ1 w
  -- the pairing splits over the boxes
  have hsplit : ∫ x, conj (f x) * w x = ∑ j, ∫ x, conj (g j x) * cutV χ w j x := by
    rw [← integral_finsetSum _ fun j _ => integrable_conj_mul ((g j).memLp 2) (iV j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hg, cutV, map_mul, Complex.conj_ofReal]
    by_cases hx : f x = 0
    · simp [hx]
    · have h1 := hf x hx
      have : ∑ j, (χ j x : ℂ) * conj (f x) * ((χ j x : ℂ) * w x) =
          ((∑ j, χ j x ^ 2 : ℝ) : ℂ) * (conj (f x) * w x) := by
        push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, h1]; simp
  have hN : negNorm μ f = ∑ j, (∫ x, conj (g j x) * cutV χ w j x).re := by
    have := congrArg Complex.re ((integral_conj_mul_res hμ f).symm.trans hsplit)
    simpa [Complex.re_sum] using this
  have hpair : ∀ j, (∫ x, conj (g j x) * cutV χ w j x).re ≤
      C / 2 * negNorm μ (g j) + 1 / (2 * C) * ∫ x, energy μ (cutV χ w j) (cutD χ χ' w j) x := by
    intro j
    have := re_pair_le hμ hC0 (res μ (g j)) (g j) (res_eq hμ (g j)) (iV j) (iD j)
      (fun k x => hasLineDerivAt_cutV hχd w j k x)
    rwa [integral_energy_res hμ] at this
  have iE : ∀ j, Integrable (energy μ (cutV χ w j) (cutD χ χ' w j)) := fun j =>
    (((memLp_two_iff_integrable_sq_norm (iV j).aestronglyMeasurable).1 (iV j)).const_mul _).add
      ((integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq_norm (iD j k).aestronglyMeasurable).1 (iD j k)).const_mul _)
  have iEw : Integrable (energy μ w (fun k y => (∂_{ej k} w : 𝓢(E3, ℂ)) y)) :=
    ((integrable_norm_sq w).const_mul _).add
      ((integrable_finsetSum _ fun k _ => integrable_norm_sq _).const_mul _)
  have hloc : ∑ j, ∫ x, energy μ (cutV χ w j) (cutD χ χ' w j) x ≤ C * negNorm μ f := by
    rw [← integral_finsetSum _ fun j _ => iE j, ← integral_energy_res hμ f, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun j _ => iE j) (iEw.const_mul _)
      fun x => ?_
    exact loc_pt hμ hG0 (fun j => χ j x) (fun j => χ' j x) (w x)
      (fun k => (∂_{ej k} w : 𝓢(E3, ℂ)) x) (hχ1 x) (hG x)
  have hfin := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair j
  rw [← hN, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hfin
  have h2 := mul_le_mul_of_nonneg_left hloc (by positivity : (0:ℝ) ≤ 1 / (2 * C))
  have h3 : 1 / (2 * C) * (C * negNorm μ f) = negNorm μ f / 2 := by field_simp
  rw [h3] at h2
  nlinarith

end Summing



theorem integrable_inv_add_sq {a : ℝ} (ha : 0 < a) : Integrable fun s : ℝ => (a + s ^ 2)⁻¹ := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have h := (integrable_inv_one_add_sq.comp_div hs.ne').const_mul a⁻¹
  refine h.congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [div_pow, Real.sq_sqrt ha.le]
  field_simp

theorem integral_inv_add_sq {a : ℝ} (ha : 0 < a) : ∫ s : ℝ, (a + s ^ 2)⁻¹ = π / √a := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have e : ∀ s : ℝ, (a + s ^ 2)⁻¹ = a⁻¹ * (1 + (s / √a) ^ 2)⁻¹ := fun s => by
    simp only [div_pow, Real.sq_sqrt ha.le]; field_simp
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hs, smul_eq_mul]
  have h2 : √a * √a = a := Real.mul_self_sqrt ha.le
  calc a⁻¹ * (√a * π) = (√a * √a)⁻¹ * (√a * π) := by rw [h2]
    _ = π / √a := by field_simp

/-- **Subordination**: `1 / √(λ + π²|ξ|²) = (1/π) ∫ (λ + s² + π²|ξ|²)⁻¹ ds`. -/
theorem inv_halfWeight_eq {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    (halfWeight lam ξ)⁻¹ = 1 / π * ∫ s : ℝ, resSym (lam + s ^ 2) ξ := by
  have ha : 0 < lam + π ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have e : ∀ s : ℝ, resSym (lam + s ^ 2) ξ = (lam + π ^ 2 * ‖ξ‖ ^ 2 + s ^ 2)⁻¹ := fun s => by
    unfold resSym; ring_nf
  simp_rw [e]
  rw [integral_inv_add_sq ha, halfWeight]
  field_simp

theorem integrable_resSym_s {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    Integrable fun s : ℝ => resSym (lam + s ^ 2) ξ := by
  have ha : 0 < lam + π ^ 2 * ‖ξ‖ ^ 2 := by positivity
  refine (integrable_inv_add_sq ha).congr (Filter.Eventually.of_forall fun s => ?_)
  unfold resSym; ring_nf

theorem resSym_le {μ : ℝ} (hμ : 0 < μ) (ξ : E3) : resSym μ ξ ≤ μ⁻¹ := by
  unfold resSym
  exact inv_anti₀ hμ (le_add_of_nonneg_right (by positivity))

theorem continuous_resSym_uncurry {lam : ℝ} (hlam : 0 < lam) :
    Continuous fun p : E3 × ℝ => resSym (lam + p.2 ^ 2) p.1 := by
  have hc : Continuous fun p : E3 × ℝ => lam + p.2 ^ 2 + π ^ 2 * ‖p.1‖ ^ 2 := by fun_prop
  exact hc.inv₀ fun p => (by positivity : 0 < lam + p.2 ^ 2 + π ^ 2 * ‖p.1‖ ^ 2).ne'

/-- The `H^{-1/2}_λ` integral as an average of `H⁻¹_{λ+s²}` integrals, in `ℝ≥0∞`. -/
theorem ofReal_integral_div_halfWeight {lam : ℝ} (hlam : 0 < lam) {F : E3 → ℝ}
    (hF0 : ∀ ξ, 0 ≤ F ξ) (hFm : Measurable F) (hFi : Integrable F) :
    ENNReal.ofReal (∫ ξ, F ξ / halfWeight lam ξ) =
      ∫⁻ s : ℝ, ENNReal.ofReal (1 / π * ∫ ξ, F ξ * resSym (lam + s ^ 2) ξ) := by
  have hw : ∀ ξ, 0 < halfWeight lam ξ := fun ξ => Real.sqrt_pos.2 (by positivity)
  have hwm := measurable_halfWeight lam
  -- integrability of `F / w` and of `F · resSym`
  have hiw : Integrable fun ξ => F ξ / halfWeight lam ξ := by
    refine (hFi.div_const (√lam)).mono' (hFm.div hwm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hF0 ξ) (hw ξ).le)]
    refine div_le_div_of_nonneg_left (hF0 ξ) (Real.sqrt_pos.2 hlam) ?_
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hir : ∀ s : ℝ, Integrable fun ξ => 1 / π * (F ξ * resSym (lam + s ^ 2) ξ) := by
    intro s
    have hμ : 0 < lam + s ^ 2 := by positivity
    refine ((hFi.mul_const (lam + s ^ 2)⁻¹).const_mul (1 / π)).mono'
      ((hFm.mul ((continuous_resSym_uncurry hlam).comp
        (Continuous.prodMk continuous_id continuous_const)).measurable).const_mul
          _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    have hr := resSym_pos hμ ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (hF0 ξ) hr.le))]
    gcongr
    · exact hF0 ξ
    · exact resSym_le hμ ξ
  rw [ofReal_integral_eq_lintegral_ofReal hiw
    (Filter.Eventually.of_forall fun ξ => div_nonneg (hF0 ξ) (hw ξ).le)]
  have hin : ∀ ξ, ENNReal.ofReal (F ξ / halfWeight lam ξ) =
      ∫⁻ s : ℝ, ENNReal.ofReal (1 / π * (F ξ * resSym (lam + s ^ 2) ξ)) := by
    intro ξ
    rw [div_eq_mul_inv, inv_halfWeight_eq hlam, ← integral_const_mul, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun s => ?_; ring_nf
    · exact ((integrable_resSym_s hlam ξ).const_mul _).const_mul _
    · exact Filter.Eventually.of_forall fun s => mul_nonneg (hF0 ξ) (mul_nonneg
        (by positivity) (resSym_pos (by positivity : 0 < lam + s ^ 2) ξ).le)
  simp_rw [hin]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun s => ?_
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hir s)]
    exact Filter.Eventually.of_forall fun ξ => mul_nonneg (by positivity)
      (mul_nonneg (hF0 ξ) (resSym_pos (by positivity : 0 < lam + s ^ 2) ξ).le)
  · refine Measurable.aemeasurable (Measurable.ennreal_ofReal ?_)
    exact ((hFm.comp measurable_fst).mul (continuous_resSym_uncurry hlam).measurable).const_mul _

/-- **Subordination step**: an `H⁻¹_μ` comparison for every `μ ≥ λ` passes to `H^{-1/2}_λ`. -/
theorem integral_div_halfWeight_le {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) {F H : E3 → ℝ}
    (hF0 : ∀ ξ, 0 ≤ F ξ) (hFm : Measurable F) (hFi : Integrable F)
    (hH0 : ∀ ξ, 0 ≤ H ξ) (hHm : Measurable H) (hHi : Integrable H)
    (hcmp : ∀ s : ℝ, ∫ ξ, F ξ * resSym (lam + s ^ 2) ξ ≤
      C * ∫ ξ, H ξ * resSym (lam + s ^ 2) ξ) :
    ∫ ξ, F ξ / halfWeight lam ξ ≤ C * ∫ ξ, H ξ / halfWeight lam ξ := by
  have hHw : 0 ≤ ∫ ξ, H ξ / halfWeight lam ξ :=
    integral_nonneg fun ξ => div_nonneg (hH0 ξ) (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hHw), ENNReal.ofReal_mul hC,
    ofReal_integral_div_halfWeight hlam hF0 hFm hFi,
    ofReal_integral_div_halfWeight hlam hH0 hHm hHi,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hcmp s
  have hπ : 0 ≤ 1 / π := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hπ]


theorem continuous_resSym {μ : ℝ} (hμ : 0 < μ) : Continuous (resSym μ) := by
  have hc : Continuous fun ξ : E3 => μ + π ^ 2 * ‖ξ‖ ^ 2 := by fun_prop
  exact hc.inv₀ fun ξ => (by positivity : 0 < μ + π ^ 2 * ‖ξ‖ ^ 2).ne'

theorem integrable_mul_resSym {μ : ℝ} (hμ : 0 < μ) (u : 𝓢(E3, ℂ)) :
    Integrable fun ξ => ‖𝓕 u ξ‖ ^ 2 * resSym μ ξ := by
  refine ((integrable_norm_sq (𝓕 u)).mul_const μ⁻¹).mono'
    ((integrable_norm_sq (𝓕 u)).1.mul (continuous_resSym hμ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hr := resSym_pos hμ ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hr.le)]
  exact mul_le_mul_of_nonneg_left (resSym_le hμ ξ) (sq_nonneg _)

/-- The summing property of `H^{-1/2}_λ` for a partition `∑ χ_j² = 1`, with constant `Cov`. -/
def HalfSobolevSumming {ι : Type*} [Fintype ι] (χ : ι → E3 → ℝ) (lam Cov : ℝ) : Prop :=
  ∀ (f : SchwartzMap E3 ℂ) (g : ι → SchwartzMap E3 ℂ),
    (∀ x, f x ≠ 0 → ∑ j, χ j x ^ 2 = 1) → (∀ j x, g j x = (χ j x : ℂ) * f x) →
    ∫ ξ, ‖FourierTransform.fourier (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ ≤
      Cov * ∑ j, ∫ ξ, ‖FourierTransform.fourier (g j : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ

/-- **BR-11d-3 headline.** A `C¹` partition with `∑ χⱼ² ≤ 1`, `∑ ‖Dχⱼ‖² ≤ G²` satisfies
`HalfSobolevSumming` with `Cov = (1 + G / (2√λ))²`. The Lipschitz hypotheses `_hL0`, `_hL` are
part of the agreed statement and are not used. -/
theorem halfSobolevSumming_of {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ}
    {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {L G lam : ℝ} (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχm : ∀ j, Measurable (χ j)) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (_hL0 : 0 ≤ L) (hG0 : 0 ≤ G) (_hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (hlam : 0 < lam)
    (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1) :
    HalfSobolevSumming χ lam (sumConst lam L G) := by
  intro f g hf hg
  simp only [← SchwartzMap.fourier_coe]
  have hC : 0 ≤ sumConst lam L G := sq_nonneg _
  have hFm : ∀ u : 𝓢(E3, ℂ), Measurable fun ξ => ‖𝓕 u ξ‖ ^ 2 :=
    fun u => ((𝓕 u).continuous.norm.pow 2).measurable
  have hFi : ∀ j, Integrable fun ξ => ‖𝓕 (g j) ξ‖ ^ 2 / halfWeight lam ξ := by
    intro j
    have hw : ∀ ξ, 0 < halfWeight lam ξ := fun ξ => Real.sqrt_pos.2 (by positivity)
    refine ((integrable_norm_sq (𝓕 (g j))).div_const (√lam)).mono'
      ((hFm _).div (measurable_halfWeight lam)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hw ξ).le)]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.2 hlam) ?_
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  rw [← integral_finsetSum _ fun j _ => hFi j]
  simp_rw [← Finset.sum_div]
  refine integral_div_halfWeight_le hlam hC (fun ξ => sq_nonneg _) (hFm f)
    (integrable_norm_sq _) (fun ξ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.measurable_sum _ fun j _ => hFm (g j))
    (integrable_finsetSum _ fun j _ => integrable_norm_sq _) fun s => ?_
  have hμ : 0 < lam + s ^ 2 := by positivity
  have h1 := negNorm_le_sum hχd hχm hχ'm hG0 hG hχ1 hμ f g hf hg
  have hsum : ∑ j, negNorm (lam + s ^ 2) (g j) =
      ∫ ξ, (∑ j, ‖𝓕 (g j) ξ‖ ^ 2) * resSym (lam + s ^ 2) ξ := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => integrable_mul_resSym hμ _]
    rfl
  have hmono : (1 + G / (2 * √(lam + s ^ 2))) ^ 2 ≤ sumConst lam L G := by
    unfold sumConst
    have h2 : √lam ≤ √(lam + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h3 : G / (2 * √(lam + s ^ 2)) ≤ G / (2 * √lam) :=
      div_le_div_of_nonneg_left hG0 (by positivity) (by linarith)
    have h4 : 0 ≤ G / (2 * √(lam + s ^ 2)) := by positivity
    nlinarith
  have hN0 : 0 ≤ ∑ j, negNorm (lam + s ^ 2) (g j) :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun ξ =>
      mul_nonneg (sq_nonneg _) (resSym_pos hμ ξ).le
  rw [← hsum]
  exact h1.trans (mul_le_mul_of_nonneg_right hmono hN0)


/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

/-- The Fourier transform on `L²(ℝ³)`. -/
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

section SummingL2

variable {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ} {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {G : ℝ}

/-- Pointwise localization, integrated: `∑ⱼ ‖χⱼ w‖²_{H¹_μ} ≤ (1 + G/(2√μ))² ‖w‖²_{H¹_μ}`. -/
theorem sum_integral_energy_cut_le (hχm : ∀ j, Measurable (χ j))
    (hχ'm : ∀ j v, Measurable fun x => χ' j x v) (hG0 : 0 ≤ G)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1) {μ : ℝ} (hμ : 0 < μ)
    (w : 𝓢(E3, ℂ)) :
    ∑ j, ∫ x, energy μ (cutV χ w j) (cutD χ χ' w j) x ≤
      (1 + G / (2 * √μ)) ^ 2 * ∫ x, energy μ w (fun k y => (∂_{ej k} w : 𝓢(E3, ℂ)) y) x := by
  have iV : ∀ j, MemLp (cutV χ w j) 2 := memLp_cutV hχm hχ1 w
  have iD : ∀ j k, MemLp (cutD χ χ' w j k) 2 := memLp_cutD hχm hχ'm hG0 hG hχ1 w
  have iE : ∀ j, Integrable (energy μ (cutV χ w j) (cutD χ χ' w j)) := fun j =>
    (((memLp_two_iff_integrable_sq_norm (iV j).aestronglyMeasurable).1 (iV j)).const_mul _).add
      ((integrable_finsetSum _ fun k _ =>
        (memLp_two_iff_integrable_sq_norm (iD j k).aestronglyMeasurable).1 (iD j k)).const_mul _)
  have iEw : Integrable (energy μ w (fun k y => (∂_{ej k} w : 𝓢(E3, ℂ)) y)) :=
    ((integrable_norm_sq w).const_mul _).add
      ((integrable_finsetSum _ fun k _ => integrable_norm_sq _).const_mul _)
  rw [← integral_finsetSum _ fun j _ => iE j, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ => iE j) (iEw.const_mul _) fun x => ?_
  exact loc_pt hμ hG0 (fun j => χ j x) (fun j => χ' j x) (w x)
    (fun k => (∂_{ej k} w : 𝓢(E3, ℂ)) x) (hχ1 x) (hG x)

/-! ### `L²` data

The Schwartz statements above need `gⱼ = χⱼ f` to be Schwartz, which for a merely `C¹` partition
is usually false. The versions below take `f, gⱼ ∈ L²` with the norm defined through the
`L²` Fourier transform; they are proved by density of Schwartz functions in `L²`. -/

omit [Fintype ι] in
theorem measurable_resSym {μ : ℝ} (hμ : 0 < μ) : Measurable (resSym μ) :=
  (continuous_resSym hμ).measurable

omit [Fintype ι] in
theorem abs_resSym_le {μ : ℝ} (hμ : 0 < μ) (ξ : E3) : |resSym μ ξ| ≤ μ⁻¹ := by
  rw [abs_of_pos (resSym_pos hμ ξ)]; exact resSym_le hμ ξ

omit [Fintype ι] in
theorem abs_sqrt_resSym_le {μ : ℝ} (hμ : 0 < μ) (ξ : E3) : |√(resSym μ ξ)| ≤ √μ⁻¹ := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (resSym_le hμ ξ)

/-- `H⁻¹_μ` energy of `f ∈ L²`, through the `L²` Fourier transform. -/
noncomputable def negNormL2 (μ : ℝ) (f : L2) : ℝ := ∫ ξ, ‖(𝓕₂ f : L2) ξ‖ ^ 2 * resSym μ ξ

/-- The resolvent `(μ - Δ/4)⁻¹` on `L²`. -/
noncomputable def resL2 {μ : ℝ} (hμ : 0 < μ) : L2 →ₗ[ℂ] L2 :=
  fmul (measurable_resSym hμ) (abs_resSym_le hμ)

omit [Fintype ι] in
theorem continuous_resL2 {μ : ℝ} (hμ : 0 < μ) : Continuous (resL2 hμ) :=
  (LinearMap.mkContinuous _ μ⁻¹ fun f => norm_fmul_le _ _ f).continuous

omit [Fintype ι] in
theorem negNormL2_eq_norm_sq {μ : ℝ} (hμ : 0 < μ) (f : L2) :
    negNormL2 μ f = ‖fmul ((measurable_resSym hμ).sqrt) (abs_sqrt_resSym_le hμ) f‖ ^ 2 := by
  rw [norm_fmul_sq, negNormL2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only []
  rw [Real.sq_sqrt (resSym_pos hμ ξ).le, mul_comm]

omit [Fintype ι] in
theorem continuous_negNormL2 {μ : ℝ} (hμ : 0 < μ) : Continuous (negNormL2 μ) := by
  have h := (LinearMap.mkContinuous
    (fmul ((measurable_resSym hμ).sqrt) (abs_sqrt_resSym_le hμ)) (√μ⁻¹)
    fun f => norm_fmul_le _ _ f).continuous
  rw [show negNormL2 μ = fun f => ‖fmul ((measurable_resSym hμ).sqrt) (abs_sqrt_resSym_le hμ) f‖ ^ 2
    from funext (negNormL2_eq_norm_sq hμ)]
  exact h.norm.pow 2

omit [Fintype ι] in
theorem negNormL2_eq_re_inner {μ : ℝ} (hμ : 0 < μ) (f : L2) :
    negNormL2 μ f = (⟪f, resL2 hμ f⟫).re := by
  rw [← inner_conj_symm f (resL2 hμ f), Complex.conj_re, resL2, inner_fmul_self,
    Complex.ofReal_re, negNormL2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only []; ring

omit [Fintype ι] in
theorem negNormL2_toLp {μ : ℝ} (φ : 𝓢(E3, ℂ)) : negNormL2 μ (φ.toLp 2) = negNorm μ φ := by
  have hF : (𝓕₂ (φ.toLp 2) : L2) = (𝓕 (φ : 𝓢(E3, ℂ))).toLp 2 := SchwartzMap.toLp_fourier_eq φ
  rw [negNormL2, negNorm, hF]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 φ).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ]

omit [Fintype ι] in
theorem resL2_toLp {μ : ℝ} (hμ : 0 < μ) (φ : 𝓢(E3, ℂ)) :
    resL2 hμ (φ.toLp 2) = (res μ φ).toLp 2 := by
  have hF : (𝓕₂ (φ.toLp 2) : L2) = (𝓕 (φ : 𝓢(E3, ℂ))).toLp 2 := SchwartzMap.toLp_fourier_eq φ
  have hR : (𝓕₂ ((res μ φ).toLp 2) : L2) = (𝓕 (res μ φ : 𝓢(E3, ℂ))).toLp 2 :=
    SchwartzMap.toLp_fourier_eq (res μ φ)
  apply (𝓕₂).injective
  rw [resL2, fmul_apply, LinearIsometryEquiv.apply_symm_apply, hF, hR]
  refine Lp.ext ?_
  filter_upwards [mulOp_ae (measurable_resSym hμ) (abs_resSym_le hμ) ((𝓕 φ).toLp 2),
    (𝓕 φ).coeFn_toLp 2 volume, (𝓕 (res μ φ)).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, fourier_res hμ]

omit [Fintype ι] in
theorem inner_toLp_eq {a : E3 → ℂ} (ha : MemLp a 2) (b : E3 → ℂ) (hb : MemLp b 2) :
    ⟪ha.toLp a, hb.toLp b⟫ = ∫ x, conj (a x) * b x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

omit [Fintype ι] in
/-- **Duality step for `L²` data**, by density from `re_pair_le`. -/
theorem re_inner_le_L2 {μ s : ℝ} (hμ : 0 < μ) (hs : 0 < s) (g : L2) {v : E3 → ℂ}
    {dv : Fin 3 → E3 → ℂ} (hv : MemLp v 2) (hdv : ∀ k, MemLp (dv k) 2)
    (hd : ∀ k x, HasLineDerivAt ℝ v (dv k x) x (ej k)) :
    (⟪g, hv.toLp v⟫).re ≤ s / 2 * negNormL2 μ g + 1 / (2 * s) * ∫ x, energy μ v dv x := by
  have hc1 : Continuous fun g : L2 => (⟪g, hv.toLp v⟫).re :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have hc2 : Continuous fun g : L2 => s / 2 * negNormL2 μ g + 1 / (2 * s) * ∫ x, energy μ v dv x :=
    (continuous_const.mul (continuous_negNormL2 hμ)).add continuous_const
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).induction_on g (isClosed_le hc1 hc2) fun φ => ?_
  simp only [SchwartzMap.toLpCLM_apply]
  have e : (φ.toLp 2 volume : L2) = (φ.memLp 2 volume).toLp φ := rfl
  rw [negNormL2_toLp, ← integral_energy_res hμ φ, e, inner_toLp_eq]
  exact re_pair_le hμ hs (res μ φ) φ (res_eq hμ φ) hv hdv hd

/-- **`H⁻¹_μ` summing step for `L²` data.** -/
theorem negNormL2_le_sum (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχm : ∀ j, Measurable (χ j)) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (hG0 : 0 ≤ G) (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1)
    {μ : ℝ} (hμ : 0 < μ) (f : L2) (g : ι → L2)
    (hf : ∀ᵐ x ∂(volume : Measure E3), f x ≠ 0 → ∑ j, χ j x ^ 2 = 1)
    (hg : ∀ j, (g j : E3 → ℂ) =ᵐ[volume] fun x => (χ j x : ℂ) * f x) :
    negNormL2 μ f ≤ (1 + G / (2 * √μ)) ^ 2 * ∑ j, negNormL2 μ (g j) := by
  set C := (1 + G / (2 * √μ)) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  set A := ∑ j, negNormL2 μ (g j)
  set Φ : L2 → ℝ := fun ψ => (⟪f, resL2 hμ ψ⟫).re - negNormL2 μ ψ / 2 with hΦdef
  have hΦc : Continuous Φ :=
    (Complex.continuous_re.comp (continuous_const.inner (continuous_resL2 hμ))).sub
      ((continuous_negNormL2 hμ).div_const 2)
  have hΦ : ∀ φ : 𝓢(E3, ℂ), Φ (φ.toLp 2) ≤ C / 2 * A := by
    intro φ
    set w := res μ φ
    have iV : ∀ j, MemLp (cutV χ w j) 2 := memLp_cutV hχm hχ1 w
    have key : ⟪f, (w.toLp 2 : L2)⟫ = ∑ j, ⟪g j, (iV j).toLp (cutV χ w j)⟫ := by
      rw [MeasureTheory.L2.inner_def]
      simp_rw [MeasureTheory.L2.inner_def]
      rw [← integral_finsetSum _ fun j _ => MeasureTheory.L2.integrable_inner _ _]
      refine integral_congr_ae ?_
      filter_upwards [hf, w.coeFn_toLp 2 volume, ae_all_iff.2 hg,
        ae_all_iff.2 fun j => (iV j).coeFn_toLp] with x hx hw hgx hvx
      simp only [hw, hgx, hvx, RCLike.inner_apply, cutV, map_mul,
        Complex.conj_ofReal]
      by_cases h0 : f x = 0
      · simp [h0]
      · have h1 := hx h0
        have : ∑ j, (χ j x : ℂ) * w x * ((χ j x : ℂ) * conj (f x)) =
            ((∑ j, χ j x ^ 2 : ℝ) : ℂ) * (w x * conj (f x)) := by
          push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, h1]; simp
    have hpair : ∀ j, (⟪g j, (iV j).toLp (cutV χ w j)⟫).re ≤
        C / 2 * negNormL2 μ (g j) +
          1 / (2 * C) * ∫ x, energy μ (cutV χ w j) (cutD χ χ' w j) x := fun j =>
      re_inner_le_L2 hμ hC0 (g j) (iV j) (memLp_cutD hχm hχ'm hG0 hG hχ1 w j)
        (fun k x => hasLineDerivAt_cutV hχd w j k x)
    have hloc := sum_integral_energy_cut_le hχm hχ'm hG0 hG hχ1 hμ w
    rw [integral_energy_res hμ φ] at hloc
    have hfin := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.re_sum,
      ← key] at hfin
    have h2 := mul_le_mul_of_nonneg_left hloc (by positivity : (0:ℝ) ≤ 1 / (2 * C))
    have h3 : 1 / (2 * C) * (C * negNorm μ φ) = negNorm μ φ / 2 := by field_simp
    rw [h3] at h2
    simp only [hΦdef, resL2_toLp hμ, negNormL2_toLp]
    linarith
  have hfΦ : Φ f ≤ C / 2 * A :=
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top).induction_on f (isClosed_le hΦc continuous_const) fun φ => hΦ φ
  simp only [hΦdef, ← negNormL2_eq_re_inner hμ] at hfΦ
  linarith

omit [Fintype ι] in
theorem measurable_normSq_L2 (u : L2) : Measurable fun ξ => ‖(u : E3 → ℂ) ξ‖ ^ 2 :=
  ((Lp.stronglyMeasurable u).norm.pow 2).measurable

omit [Fintype ι] in
theorem integrable_div_halfWeight_L2 {lam : ℝ} (hlam : 0 < lam) (u : L2) :
    Integrable fun ξ => ‖(u : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hw : ∀ ξ, 0 < halfWeight lam ξ := fun ξ => Real.sqrt_pos.2 (by positivity)
  refine ((integrable_norm_sq_L2 u).div_const (√lam)).mono'
    ((measurable_normSq_L2 u).div (measurable_halfWeight lam)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hw ξ).le)]
  refine div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.2 hlam) ?_
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

omit [Fintype ι] in
theorem integrable_mul_resSym_L2 {μ : ℝ} (hμ : 0 < μ) (u : L2) :
    Integrable fun ξ => ‖(u : E3 → ℂ) ξ‖ ^ 2 * resSym μ ξ :=
  (integrable_norm_sq_L2 u).mul_bdd (measurable_resSym hμ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs]; exact abs_resSym_le hμ ξ)

end SummingL2

/-- **The summing step for `L²` data**: for `f, gⱼ ∈ L²(ℝ³)` with `gⱼ = χⱼ f` a.e. and
`∑ⱼ χⱼ² = 1` a.e. on `{f ≠ 0}`, `‖f‖²_{Ḣ^{-1/2}_λ} ≤ Cov ∑ⱼ ‖gⱼ‖²_{Ḣ^{-1/2}_λ}`, where the norm is
`∫ |𝓕₂ u|² / (λ + π²|ξ|²)^{1/2}` with `𝓕₂` the `L²` Fourier transform. -/
def HalfSobolevSummingL2 {ι : Type*} [Fintype ι] (χ : ι → E3 → ℝ) (lam Cov : ℝ) : Prop :=
  ∀ (f : L2) (g : ι → L2),
    (∀ᵐ x ∂(volume : Measure E3), (f : E3 → ℂ) x ≠ 0 → ∑ j, χ j x ^ 2 = 1) →
    (∀ j, (g j : E3 → ℂ) =ᵐ[volume] fun x => (χ j x : ℂ) * (f : E3 → ℂ) x) →
    ∫ ξ, ‖((𝓕₂ f : L2) : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ ≤
      Cov * ∑ j, ∫ ξ, ‖((𝓕₂ (g j) : L2) : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ

/-- **Headline, `L²` version.** Same hypotheses and constant as `halfSobolevSumming_of`; the data
are arbitrary `L²` functions, so `χⱼ f` need not be Schwartz. -/
theorem halfSobolevSummingL2_of {ι : Type*} [Fintype ι] {χ : ι → E3 → ℝ}
    {χ' : ι → E3 → (E3 →L[ℝ] ℝ)} {L G lam : ℝ} (hχd : ∀ j x, HasFDerivAt (χ j) (χ' j x) x)
    (hχm : ∀ j, Measurable (χ j)) (hχ'm : ∀ j v, Measurable fun x => χ' j x v)
    (_hL0 : 0 ≤ L) (hG0 : 0 ≤ G) (_hL : ∀ x y, ∑ j, (χ j x - χ j y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)
    (hG : ∀ x, ∑ j, ‖χ' j x‖ ^ 2 ≤ G ^ 2) (hlam : 0 < lam)
    (hχ1 : ∀ x, ∑ j, χ j x ^ 2 ≤ 1) :
    HalfSobolevSummingL2 χ lam (sumConst lam L G) := by
  intro f g hf hg
  have hC : 0 ≤ sumConst lam L G := sq_nonneg _
  rw [← integral_finsetSum _ fun j _ => integrable_div_halfWeight_L2 hlam _]
  simp_rw [← Finset.sum_div]
  refine integral_div_halfWeight_le hlam hC (fun ξ => sq_nonneg _) (measurable_normSq_L2 _)
    (integrable_norm_sq_L2 _) (fun ξ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.measurable_sum _ fun j _ => measurable_normSq_L2 _)
    (integrable_finsetSum _ fun j _ => integrable_norm_sq_L2 _) fun s => ?_
  have hμ : 0 < lam + s ^ 2 := by positivity
  have h1 := negNormL2_le_sum hχd hχm hχ'm hG0 hG hχ1 hμ f g hf hg
  have hsum : ∑ j, negNormL2 (lam + s ^ 2) (g j) =
      ∫ ξ, (∑ j, ‖((𝓕₂ (g j) : L2) : E3 → ℂ) ξ‖ ^ 2) * resSym (lam + s ^ 2) ξ := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun j _ => integrable_mul_resSym_L2 hμ _]
    rfl
  have hmono : (1 + G / (2 * √(lam + s ^ 2))) ^ 2 ≤ sumConst lam L G := by
    unfold sumConst
    have h2 : √lam ≤ √(lam + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h3 : G / (2 * √(lam + s ^ 2)) ≤ G / (2 * √lam) :=
      div_le_div_of_nonneg_left hG0 (by positivity) (by linarith)
    have h4 : 0 ≤ G / (2 * √(lam + s ^ 2)) := by positivity
    nlinarith
  have hN0 : 0 ≤ ∑ j, negNormL2 (lam + s ^ 2) (g j) :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun ξ =>
      mul_nonneg (sq_nonneg _) (resSym_pos hμ ξ).le
  rw [← hsum]
  exact h1.trans (mul_le_mul_of_nonneg_right hmono hN0)

end MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D
