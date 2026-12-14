/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CovarianceBanding
public import MathlibExt.Probability.Statistics.PCA
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.HighDimensionalStatistics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic

/-!
# Operator-norm rate of the banded sample covariance (Bickel and Levina, 2008)

This file proves Theorem 1 of P. J. Bickel and E. Levina, "Regularized estimation of large
covariance matrices", *Ann. Statist.* 36 (2008) 199–227: for `n` i.i.d. `N(0, Σ)` observations in
`ℝ^p` with `Σ` in the bandable class `U(ε₀, α, C)` and `log p_n / n → 0`, banding the sample
covariance `Σ̂ = n⁻¹ ∑_i (X_i - X̄)(X_i - X̄)ᵀ` at width `k_n = ⌈(n⁻¹ log p_n)^{-1/(2(α+1))}⌉`
achieves the uniform operator-norm convergence rate `r_n = (n⁻¹ log p_n)^{α/(2(α+1))}` for both
`B_{k_n}(Σ̂) - Σ` and `B_{k_n}(Σ̂)⁻¹ - Σ⁻¹`.

## Implementation

* **Deterministic inverse perturbation** (`norm_inv_sub_inv_le`): for symmetric `S` with
  `ε₀ ‖x‖² ≤ ⟨x, S x⟩` (`ε₀ > 0`), Cauchy–Schwarz gives `ε₀ ‖x‖ ≤ ‖S x‖`, yielding invertibility
  of `S` with `‖S⁻¹‖ ≤ ε₀⁻¹`, and for any `B` with `‖B - S‖ ≤ ε₀ / 2`, invertibility of `B` with
  `‖B⁻¹‖ ≤ 2 ε₀⁻¹` and `‖B⁻¹ - S⁻¹‖ ≤ 2 ε₀⁻² ‖B - S‖`.
* **Gaussian quadratic and linear tails** (`measure_quad_ge_le`, `measure_mean_ge_le`): every
  normalized linear functional `L_u = (u ⬝ᵥ S *ᵥ u)^{-1/2} ⟪u, ·⟫` pushes `multivariateGaussian 0 S`
  forward to `gaussianReal 0 1`, so `Measure.pi_map_pi` reduces quadratic fluctuations to the `χ²_n`
  bound `measureReal_abs_chiSq_mean_sub_one_ge_le` and sample-mean fluctuations to Hoeffding's
  inequality `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`.
* **Polarization & union bound**: writing `X_{ij} X_{ik} - S_{jk}` via `u₊ = e_j + e_k` and
  `u₋ = e_j - e_k` and combining with `|X̄_j X̄_k|` gives an entrywise bound `2 ε₀⁻¹ t` outside an
  event of probability at most `8 p² exp(-n t² / 8)`. Choosing `t = c₁ √(log p / n)` with
  `c₁ = √(8 (2 + log(8 / η + 1) / log 2))` ensures the union bound is at most `η` for all `p ≥ 2`,
  and pairing with `norm_band_sub_le_of_mem_bandableClass` and `norm_band_le` closes both bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix.Norms.L2Operator

open MathlibExt.Probability.Statistics.CovarianceBanding

namespace MathlibExt.Probability.Statistics.CovarianceBandingRate

/-! ### Section 1: Coercivity and inverse perturbation in `L2Operator` norm -/

private lemma posSemidef_of_mem_bandableClass {p : ℕ} {ε₀ α C : ℝ} (hε₀ : 0 < ε₀)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S ∈ bandableClass ε₀ α C) : S.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hS.1, fun x => ?_⟩
  have hdot : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h1 := (hS.2.1 x).1
  simpa [star_trivial] using (mul_nonneg hε₀.le hdot).trans h1

private lemma coercivity_toEuclideanCLM {p : ℕ} {ε₀ : ℝ}
    {S : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ x : Fin p → ℝ, ε₀ * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x)
    (x : EuclideanSpace ℝ (Fin p)) :
    ε₀ * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : ‖x‖ ^ 2 = (x : Fin p → ℝ) ⬝ᵥ (x : Fin p → ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hinner : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ =
      (x : Fin p → ℝ) ⬝ᵥ S *ᵥ (x : Fin p → ℝ) :=
    Matrix.inner_toEuclideanCLM S x x
  have hcs : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ ≤
      ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ :=
    real_inner_le_norm x _
  have h1 : ε₀ * ‖x‖ ^ 2 ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ :=
    calc ε₀ * ‖x‖ ^ 2 = ε₀ * ((x : Fin p → ℝ) ⬝ᵥ (x : Fin p → ℝ)) := by rw [hsq]
      _ ≤ (x : Fin p → ℝ) ⬝ᵥ S *ᵥ (x : Fin p → ℝ) := hlow x
      _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ := hinner.symm
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ := hcs
  have h2 : ‖x‖ * (ε₀ * ‖x‖) ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ := by
    nlinarith
  exact le_of_mul_le_mul_left h2 hnorm_pos

private lemma isUnit_and_norm_inv_le_of_coercive {p : ℕ} {c : ℝ} (hc : 0 < c)
    {M : Matrix (Fin p) (Fin p) ℝ}
    (hcoer : ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖) :
    IsUnit M.det ∧ ‖M⁻¹‖ ≤ c⁻¹ := by
  have hinj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
    intro x y hxy
    have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) M (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hle := hcoer (x - y)
    rw [h0, norm_zero] at hle
    have hnorm0 : ‖x - y‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  have hlin_inj : Function.Injective M.mulVecLin := by
    intro x y hxy
    have hxy' : M *ᵥ x = M *ᵥ y := hxy
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 y) := by
      rw [Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp, hxy']
    have h2 := hinj h1
    exact congrArg WithLp.ofLp h2
  have hunit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr fun hdet => by
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      exact hv0 (hlin_inj (by simpa [Matrix.mulVecLin_apply] using hv))
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hnorm : ‖M⁻¹‖ ≤ c⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y => ?_
    have hcomp : Matrix.toEuclideanCLM (𝕜 := ℝ) M (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ y) = y := by
      have : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (M * M⁻¹) := (map_mul _ M M⁻¹).symm
      calc Matrix.toEuclideanCLM (𝕜 := ℝ) M (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ y)
          = ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹)) y := rfl
        _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (M * M⁻¹) y := by rw [this]
        _ = Matrix.toEuclideanCLM (𝕜 := ℝ) 1 y := by rw [hmul]
        _ = y := by simp
    have hle := hcoer (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ y)
    rw [hcomp] at hle
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  exact ⟨hunit, hnorm⟩

private lemma norm_inv_sub_inv_le {p : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {S B : Matrix (Fin p) (Fin p) ℝ}
    (hlow : ∀ x : Fin p → ℝ, ε₀ * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x)
    (hBS : ‖B - S‖ ≤ ε₀ / 2) :
    ‖B⁻¹ - S⁻¹‖ ≤ 2 * ε₀⁻¹ ^ 2 * ‖B - S‖ := by
  have hScoer := coercivity_toEuclideanCLM hlow
  obtain ⟨hSunit, hSinv⟩ := isUnit_and_norm_inv_le_of_coercive hε₀ hScoer
  have hBcoer : ∀ x : EuclideanSpace ℝ (Fin p),
      (ε₀ / 2) * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ := by
    intro x
    have htri : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S x‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B x‖ +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B - S) x‖ := by
      have : Matrix.toEuclideanCLM (𝕜 := ℝ) S x =
          Matrix.toEuclideanCLM (𝕜 := ℝ) B x -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (B - S) x := by
        simp [map_sub]
      rw [this]
      exact norm_sub_le _ _
    have hdiff : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B - S) x‖ ≤ ‖B - S‖ * ‖x‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (B - S)).le_opNorm x
    have h1 := hScoer x
    have h2 : ‖B - S‖ * ‖x‖ ≤ (ε₀ / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hBS (norm_nonneg x)
    linarith
  obtain ⟨hBunit, hBinv⟩ := isUnit_and_norm_inv_le_of_coercive (half_pos hε₀) hBcoer
  have hBinv' : ‖B⁻¹‖ ≤ 2 * ε₀⁻¹ := by
    have : (ε₀ / 2)⁻¹ = 2 * ε₀⁻¹ := by field_simp [hε₀.ne']
    rwa [this] at hBinv
  have hid : B⁻¹ - S⁻¹ = B⁻¹ * (S - B) * S⁻¹ := by
    calc B⁻¹ - S⁻¹ = B⁻¹ * (S * S⁻¹) - (B⁻¹ * B) * S⁻¹ := by
          rw [Matrix.mul_nonsing_inv S hSunit, Matrix.nonsing_inv_mul B hBunit,
            Matrix.mul_one, Matrix.one_mul]
      _ = B⁻¹ * S * S⁻¹ - B⁻¹ * B * S⁻¹ := by rw [Matrix.mul_assoc B⁻¹ S S⁻¹]
      _ = (B⁻¹ * S - B⁻¹ * B) * S⁻¹ := by rw [Matrix.sub_mul]
      _ = B⁻¹ * (S - B) * S⁻¹ := by rw [Matrix.mul_sub]
  rw [hid]
  have hSB : ‖S - B‖ = ‖B - S‖ := norm_sub_rev S B
  calc ‖B⁻¹ * (S - B) * S⁻¹‖
      ≤ ‖B⁻¹ * (S - B)‖ * ‖S⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖B⁻¹‖ * ‖S - B‖) * ‖S⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖B⁻¹‖ * ‖S⁻¹‖ * ‖B - S‖ := by rw [hSB]; ring
    _ ≤ (2 * ε₀⁻¹) * ε₀⁻¹ * ‖B - S‖ := by
        have hmul : ‖B⁻¹‖ * ‖S⁻¹‖ ≤ (2 * ε₀⁻¹) * ε₀⁻¹ :=
          mul_le_mul hBinv' hSinv (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ = 2 * ε₀⁻¹ ^ 2 * ‖B - S‖ := by ring

/-! ### Section 2: Multivariate Gaussian linear and quadratic concentration -/

private lemma map_normed_inner_multivariateGaussian {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (u : EuclideanSpace ℝ (Fin p))
    (hv : 0 < (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ)) :
    let v := (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ)
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := (Real.sqrt v)⁻¹ • innerSL ℝ u
    (multivariateGaussian 0 S).map L = gaussianReal 0 1 := by
  intro v L
  rw [IsGaussian.map_eq_gaussianReal]
  have hmean : (multivariateGaussian 0 S)[L] = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
      map_zero]
  have hvar : Var[L; multivariateGaussian 0 S] = 1 := by
    have hLfun : (L : EuclideanSpace ℝ (Fin p) → ℝ) = fun x => (Real.sqrt v)⁻¹ * ⟪u, x⟫ := by
      ext x; simp [L]
    rw [hLfun, variance_const_mul]
    have hcov : Var[fun x : EuclideanSpace ℝ (Fin p) => ⟪u, x⟫; multivariateGaussian 0 S] = v := by
      rw [← covariance_self (Measurable.aemeasurable (by fun_prop)),
        ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hS]
    rw [hcov, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  rw [hmean, hvar, Real.toNNReal_one]

private lemma map_pi_normed_inner {n p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (u : EuclideanSpace ℝ (Fin p))
    (hv : 0 < (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ)) :
    let v := (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ)
    (Measure.pi fun _ : Fin n => multivariateGaussian 0 S).map
        (fun X i => (Real.sqrt v)⁻¹ * ⟪u, X i⟫) =
      Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
  intro v
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := (Real.sqrt v)⁻¹ • innerSL ℝ u
  have hLmap : (multivariateGaussian 0 S).map L = gaussianReal 0 1 :=
    map_normed_inner_multivariateGaussian hS u hv
  have hsig : ∀ _ : Fin n, SigmaFinite ((multivariateGaussian 0 S).map L) := fun _ => by
    rw [hLmap]; infer_instance
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => multivariateGaussian 0 S)
    (f := fun _ => (L : EuclideanSpace ℝ (Fin p) → ℝ))
    (fun _ => L.continuous.measurable.aemeasurable)
  change (Measure.pi fun _ : Fin n => multivariateGaussian 0 S).map (fun X i => L (X i)) = _
  rw [hpi]
  congr 1; funext i; exact hLmap

private lemma measure_quad_ge_le {n p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (u : EuclideanSpace ℝ (Fin p))
    (hv : 0 < (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let v := (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ)
    (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
        {X | v * t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪u, X i⟫ ^ 2) - v|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * t ^ 2 / 8)) := by
  intro v
  let Φ : (Fin n → EuclideanSpace ℝ (Fin p)) → (Fin n → ℝ) :=
    fun X i => (Real.sqrt v)⁻¹ * ⟪u, X i⟫
  let A : Set (Fin n → ℝ) := {z | t ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, z i ^ 2) - 1|}
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous (fun z : Fin n → ℝ => |(1 / (n : ℝ)) * (∑ i : Fin n, z i ^ 2) - 1|) :=
      by fun_prop
    exact (isClosed_le continuous_const hcont).measurableSet
  have hΦ_meas : Measurable Φ := by fun_prop
  have hpre : Φ ⁻¹' A = {X | v * t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪u, X i⟫ ^ 2) - v|} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Φ]
    have hsum : ∑ i : Fin n, ((Real.sqrt v)⁻¹ * ⟪u, X i⟫) ^ 2 =
        v⁻¹ * ∑ i : Fin n, ⟪u, X i⟫ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt hv.le]
    have hrew : (1 / (n : ℝ)) * (∑ i : Fin n, ((Real.sqrt v)⁻¹ * ⟪u, X i⟫) ^ 2) - 1 =
        v⁻¹ * ((n : ℝ)⁻¹ * (∑ i : Fin n, ⟪u, X i⟫ ^ 2) - v) := by
      rw [hsum, one_div, mul_sub, inv_mul_cancel₀ hv.ne']
      ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hv)]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hv.le
      rwa [← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul] at this
  have hmap := map_pi_normed_inner (n := n) hS u hv
  have hmeas_eq : (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
      {X | v * t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪u, X i⟫ ^ 2) - v|} =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) A := by
    rw [← hpre, ← Measure.map_apply hΦ_meas hA_meas, hmap]
  rw [hmeas_eq]
  have hreal :=
    MathlibExt.Probability.HighDimensionalStatisticsWanted.measureReal_abs_chiSq_mean_sub_one_ge_le
      n ht0 ht1
  have hlt : (Measure.pi fun _ : Fin n => gaussianReal 0 1) A ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hlt]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma hasSubgaussianMGF_eval_stdGaussianPi {n : ℕ} (i : Fin n) :
    HasSubgaussianMGF (fun z : Fin n → ℝ => z i) 1
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have hid : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · exact integrable_exp_mul_gaussianReal t
    · rw [mgf_id_gaussianReal]
      simp
  have hmp : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z : Fin n → ℝ => z i) =
      gaussianReal 0 1 := (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  exact (HasSubgaussianMGF.id_map_iff (measurable_pi_apply i).aemeasurable).mp (hmp.symm ▸ hid)

private lemma measure_stdGaussianPi_mean_ge_le {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1)
        {z | s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * s ^ 2 / 2)) := by
  set P := Measure.pi fun _ : Fin n => gaussianReal 0 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hindep : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => z i) P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hindep_neg : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) => -z i) P :=
    iIndepFun_pi (X := fun _ => fun x : ℝ => -x) (fun _ => measurable_neg.aemeasurable)
  have hup : P.real {z | (n : ℝ) * s ≤ ∑ i : Fin n, z i} ≤
      Real.exp (-(n : ℝ) * s ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (c := fun _ : Fin n => (1 : ℝ≥0)) (s := Finset.univ)
      (fun i _ => hasSubgaussianMGF_eval_stdGaussianPi i) (mul_nonneg hn_pos.le hs)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    field_simp [hn_pos.ne']
  have hlow : P.real {z | (n : ℝ) * s ≤ ∑ i : Fin n, -z i} ≤
      Real.exp (-(n : ℝ) * s ^ 2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
      (c := fun _ : Fin n => (1 : ℝ≥0)) (s := Finset.univ)
      (fun i _ => (hasSubgaussianMGF_eval_stdGaussianPi i).neg) (mul_nonneg hn_pos.le hs)
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    field_simp [hn_pos.ne']
  have hsub : {z : Fin n → ℝ | s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i|} ⊆
      {z | (n : ℝ) * s ≤ ∑ i : Fin n, z i} ∪ {z | (n : ℝ) * s ≤ ∑ i : Fin n, -z i} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)] at hz
    have hz' : (n : ℝ) * s ≤ |∑ i : Fin n, z i| := by
      have := mul_le_mul_of_nonneg_left hz hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    rcases le_abs.mp hz' with h1 | h2
    · exact Or.inl h1
    · right
      rw [Finset.sum_neg_distrib]
      exact h2
  have hreal : P.real {z | s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i|} ≤
      2 * Real.exp (-(n : ℝ) * s ^ 2 / 2) := by
    calc P.real {z | s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i|}
        ≤ P.real ({z | (n : ℝ) * s ≤ ∑ i : Fin n, z i} ∪
            {z | (n : ℝ) * s ≤ ∑ i : Fin n, -z i}) := measureReal_mono hsub
      _ ≤ P.real {z | (n : ℝ) * s ≤ ∑ i : Fin n, z i} +
            P.real {z | (n : ℝ) * s ≤ ∑ i : Fin n, -z i} := measureReal_union_le _ _
      _ ≤ Real.exp (-(n : ℝ) * s ^ 2 / 2) + Real.exp (-(n : ℝ) * s ^ 2 / 2) :=
            add_le_add hup hlow
      _ = 2 * Real.exp (-(n : ℝ) * s ^ 2 / 2) := by ring
  have hlt : P {z | s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i|} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hlt]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma measure_mean_ge_le {n p : ℕ} (hn : 0 < n) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (j : Fin p) (hSjj : 0 < S j j) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
        {X | Real.sqrt (S j j) * s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * s ^ 2 / 2)) := by
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single j 1)
  have hu_dot : (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ) = S j j := by
    simp [u, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hu_inner : ∀ x : EuclideanSpace ℝ (Fin p), ⟪u, x⟫ = x j := fun x => by
    simp [u, PiLp.inner_apply]
  have hv : 0 < (u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ) := hu_dot.symm ▸ hSjj
  let Φ : (Fin n → EuclideanSpace ℝ (Fin p)) → (Fin n → ℝ) :=
    fun X i => (Real.sqrt (S j j))⁻¹ * X i j
  have hΦ_eq : Φ = fun X i =>
      (Real.sqrt ((u : Fin p → ℝ) ⬝ᵥ S *ᵥ (u : Fin p → ℝ)))⁻¹ * ⟪u, X i⟫ := by
    funext X i; simp [Φ, hu_dot, hu_inner]
  have hmap : (Measure.pi fun _ : Fin n => multivariateGaussian 0 S).map Φ =
      Measure.pi fun _ : Fin n => gaussianReal 0 1 := by
    rw [hΦ_eq]; exact map_pi_normed_inner hS u hv
  let A : Set (Fin n → ℝ) := {z | s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, z i|}
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous (fun z : Fin n → ℝ => |(n : ℝ)⁻¹ * ∑ i : Fin n, z i|) := by fun_prop
    exact (isClosed_le continuous_const hcont).measurableSet
  have hΦ_meas : Measurable Φ := by fun_prop
  have hpre : Φ ⁻¹' A = {X | Real.sqrt (S j j) * s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j|} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Φ]
    have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, (Real.sqrt (S j j))⁻¹ * X i j =
        (Real.sqrt (S j j))⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) := by
      rw [← Finset.mul_sum]; ring
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hSjj))]
    have hsq : 0 < Real.sqrt (S j j) := Real.sqrt_pos.mpr hSjj
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h hsq.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hsq.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul] at this
  have hmeas_eq : (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
      {X | Real.sqrt (S j j) * s ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j|} =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) A := by
    rw [← hpre, ← Measure.map_apply hΦ_meas hA_meas, hmap]
  rw [hmeas_eq]
  exact measure_stdGaussianPi_mean_ge_le hn hs

/-! ### Section 3: Entrywise polarization bound for the centered sample covariance -/

private lemma centered_sampleCov_apply {n p : ℕ} (hn : 0 < n)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (j k : Fin p) :
    ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i l => X i l))ᵀ *
        PCA.center (Matrix.of fun i l => X i l))) j k =
      (n : ℝ)⁻¹ * (∑ i : Fin n, X i j * X i k) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i k) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set μj : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, X i j
  set μk : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, X i k
  have hcol_j : PCA.colMean (Matrix.of fun i l => X i l) j = μj := by
    simp [PCA.colMean, μj, div_eq_inv_mul]
  have hcol_k : PCA.colMean (Matrix.of fun i l => X i l) k = μk := by
    simp [PCA.colMean, μk, div_eq_inv_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    PCA.center, Matrix.of_apply, hcol_j, hcol_k]
  have hexp : ∑ i : Fin n, (X i j - μj) * (X i k - μk) =
      (∑ i : Fin n, X i j * X i k) - μk * (∑ i : Fin n, X i j) -
        μj * (∑ i : Fin n, X i k) + (n : ℝ) * (μj * μk) := by
    have h1 : ∀ i : Fin n, (X i j - μj) * (X i k - μk) =
        X i j * X i k - μk * X i j - μj * X i k + μj * μk := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp]
  have hSj : ∑ i : Fin n, X i j = (n : ℝ) * μj := by
    simp only [μj]; field_simp [hn_ne]
  have hSk : ∑ i : Fin n, X i k = (n : ℝ) * μk := by
    simp only [μk]; field_simp [hn_ne]
  rw [hSj, hSk]
  field_simp [hn_ne]
  ring

private lemma measure_entrywise_sampleCov_sub_ge_le {n p : ℕ} (hn : 0 < n)
    {ε₀ α C : ℝ} (hε₀ : 0 < ε₀) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S ∈ bandableClass ε₀ α C) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
        {X | ∃ j k : Fin p,
          2 * ε₀⁻¹ * t <
            |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i l => X i l))ᵀ *
              PCA.center (Matrix.of fun i l => X i l)) - S) j k|} ≤
      ENNReal.ofReal ((8 * (p : ℝ) ^ 2) * Real.exp (-(n : ℝ) * t ^ 2 / 8)) := by
  set Pn := Measure.pi fun _ : Fin n => multivariateGaussian 0 S
  have hSpsd : S.PosSemidef := posSemidef_of_mem_bandableClass hε₀ hS
  let eVec : Fin p → EuclideanSpace ℝ (Fin p) := fun j => WithLp.toLp 2 (Pi.single j 1)
  have heVec_inner : ∀ (j : Fin p) (x : EuclideanSpace ℝ (Fin p)), ⟪eVec j, x⟫ = x j :=
    fun j x => by simp [eVec, PiLp.inner_apply]
  let uPlus : Fin p → Fin p → EuclideanSpace ℝ (Fin p) := fun j k => eVec j + eVec k
  let uMinus : Fin p → Fin p → EuclideanSpace ℝ (Fin p) := fun j k => eVec j - eVec k
  let vPlus : Fin p → Fin p → ℝ := fun j k =>
    (uPlus j k : Fin p → ℝ) ⬝ᵥ S *ᵥ (uPlus j k : Fin p → ℝ)
  let vMinus : Fin p → Fin p → ℝ := fun j k =>
    (uMinus j k : Fin p → ℝ) ⬝ᵥ S *ᵥ (uMinus j k : Fin p → ℝ)
  -- Bad events: quadratic for `eVec j`, `uPlus j k` (`j ≠ k`), `uMinus j k` (`j ≠ k`), and means.
  let Bdiag : Fin p → Set (Fin n → EuclideanSpace ℝ (Fin p)) := fun j =>
    {X | ((eVec j : Fin p → ℝ) ⬝ᵥ S *ᵥ (eVec j : Fin p → ℝ)) * t ≤
      |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪eVec j, X i⟫ ^ 2) -
        (eVec j : Fin p → ℝ) ⬝ᵥ S *ᵥ (eVec j : Fin p → ℝ)|}
  let Bplus : Fin p → Fin p → Set (Fin n → EuclideanSpace ℝ (Fin p)) := fun j k =>
    if j = k then ∅ else
      {X | vPlus j k * t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uPlus j k, X i⟫ ^ 2) - vPlus j k|}
  let Bminus : Fin p → Fin p → Set (Fin n → EuclideanSpace ℝ (Fin p)) := fun j k =>
    if j = k then ∅ else
      {X | vMinus j k * t ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uMinus j k, X i⟫ ^ 2) - vMinus j k|}
  let Bmean : Fin p → Set (Fin n → EuclideanSpace ℝ (Fin p)) := fun j =>
    {X | Real.sqrt (S j j) * t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j|}
  let Bad : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    (⋃ j : Fin p, Bdiag j) ∪ (⋃ j : Fin p, ⋃ k : Fin p, Bplus j k) ∪
      (⋃ j : Fin p, ⋃ k : Fin p, Bminus j k) ∪ (⋃ j : Fin p, Bmean j)
  -- Helper bounds on quadratic forms.
  have he_dot : ∀ j : Fin p, (eVec j : Fin p → ℝ) ⬝ᵥ (eVec j : Fin p → ℝ) = 1 := fun j => by
    simp [eVec, dotProduct, Pi.single_apply]
  have he_S : ∀ j : Fin p, (eVec j : Fin p → ℝ) ⬝ᵥ S *ᵥ (eVec j : Fin p → ℝ) = S j j := fun j => by
    simp [eVec, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hSjj_lo : ∀ j : Fin p, ε₀ ≤ S j j := fun j => by
    have := (hS.2.1 (eVec j)).1; rwa [he_dot j, mul_one, he_S j] at this
  have hSjj_hi : ∀ j : Fin p, S j j ≤ ε₀⁻¹ := fun j => by
    have := (hS.2.1 (eVec j)).2; rwa [he_dot j, mul_one, he_S j] at this
  have hu_dot : ∀ {j k : Fin p}, j ≠ k →
      (uPlus j k : Fin p → ℝ) ⬝ᵥ (uPlus j k : Fin p → ℝ) = 2 ∧
      (uMinus j k : Fin p → ℝ) ⬝ᵥ (uMinus j k : Fin p → ℝ) = 2 := by
    intro j k hjk
    constructor <;>
    · simp only [uPlus, uMinus, eVec, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply,
        Pi.sub_apply, dotProduct, Pi.single_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
      have hrest2 : ∑ x ∈ (Finset.univ.erase j).erase k,
          ((if x = j then (1 : ℝ) else 0) + (if x = k then 1 else 0)) *
            ((if x = j then 1 else 0) + (if x = k then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
        have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        simp [hxj, hxk]
      have hrest3 : ∑ x ∈ (Finset.univ.erase j).erase k,
          ((if x = j then (1 : ℝ) else 0) - (if x = k then 1 else 0)) *
            ((if x = j then 1 else 0) - (if x = k then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
        have hxj : x ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx)).1
        simp [hxj, hxk]
      simp [hjk, hjk.symm, hrest2, hrest3]
      norm_num
  have hS_pol : ∀ j k : Fin p, vPlus j k - vMinus j k = 4 * S j k := by
    intro j k
    have hsym : S k j = S j k := by
      have := congrFun (congrFun hS.1.eq k) j
      simpa [Matrix.transpose_apply] using this.symm
    simp only [vPlus, vMinus, uPlus, uMinus, eVec, WithLp.ofLp_add, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
      dotProduct_sub, sub_dotProduct]
    have h1 : ∀ a b : Fin p, (Pi.single a (1 : ℝ) : Fin p → ℝ) ⬝ᵥ S *ᵥ Pi.single b 1 = S a b :=
      fun a b => by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h1 j j, h1 j k, h1 k j, h1 k k, hsym]
    ring
  -- Subset inclusion: any `X` with an entry error `> 2 ε₀⁻¹ t` lies in `Bad`.
  have hsub : {X | ∃ j k : Fin p,
      2 * ε₀⁻¹ * t <
        |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i l => X i l))ᵀ *
          PCA.center (Matrix.of fun i l => X i l)) - S) j k|} ⊆ Bad := by
    intro X hX
    by_contra hnot
    simp only [Bad, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨⟨hdiag, hplus⟩, hminus⟩, hmean⟩
    rcases hX with ⟨j, k, hjk_gt⟩
    simp only [Matrix.sub_apply] at hjk_gt
    rw [centered_sampleCov_apply hn X j k] at hjk_gt
    -- Sample mean product bound `|μj * μk| ≤ ε₀⁻¹ * t`.
    have hmj : |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j| < Real.sqrt (S j j) * t := by
      simpa [Bmean] using hmean j
    have hmk : |(n : ℝ)⁻¹ * ∑ i : Fin n, X i k| < Real.sqrt (S k k) * t := by
      simpa [Bmean] using hmean k
    have hprod_mean :
        |((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i k)| ≤ ε₀⁻¹ * t := by
      rw [abs_mul]
      have hsqj : Real.sqrt (S j j) ≤ Real.sqrt ε₀⁻¹ := Real.sqrt_le_sqrt (hSjj_hi j)
      have hsqk : Real.sqrt (S k k) ≤ Real.sqrt ε₀⁻¹ := Real.sqrt_le_sqrt (hSjj_hi k)
      have h1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j| ≤ Real.sqrt ε₀⁻¹ * t :=
        hmj.le.trans (mul_le_mul_of_nonneg_right hsqj ht0.le)
      have h2 : |(n : ℝ)⁻¹ * ∑ i : Fin n, X i k| ≤ Real.sqrt ε₀⁻¹ * t :=
        hmk.le.trans (mul_le_mul_of_nonneg_right hsqk ht0.le)
      calc |(n : ℝ)⁻¹ * ∑ i : Fin n, X i j| * |(n : ℝ)⁻¹ * ∑ i : Fin n, X i k|
          ≤ (Real.sqrt ε₀⁻¹ * t) * (Real.sqrt ε₀⁻¹ * t) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = ε₀⁻¹ * (t * t) := by
            have : Real.sqrt ε₀⁻¹ * Real.sqrt ε₀⁻¹ = ε₀⁻¹ :=
              Real.mul_self_sqrt (inv_nonneg.mpr hε₀.le)
            nlinarith
        _ ≤ ε₀⁻¹ * t := by nlinarith [mul_pos (inv_pos.mpr hε₀) ht0]
    -- Second-moment bound `|n⁻¹ ∑ X_ij X_ik - S_jk| ≤ ε₀⁻¹ * t`.
    have hquad : |(n : ℝ)⁻¹ * (∑ i : Fin n, X i j * X i k) - S j k| ≤ ε₀⁻¹ * t := by
      by_cases hjk : j = k
      · subst hjk
        have hd : |(n : ℝ)⁻¹ * (∑ i : Fin n, X i j ^ 2) - S j j| < S j j * t := by
          simpa [Bdiag, heVec_inner, he_S] using hdiag j
        have hsq : ∀ i : Fin n, X i j * X i j = X i j ^ 2 := fun i => (sq _).symm
        simp_rw [hsq]
        exact hd.le.trans (mul_le_mul_of_nonneg_right (hSjj_hi j) ht0.le)
      · have hp_bd : |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uPlus j k, X i⟫ ^ 2) - vPlus j k| <
            vPlus j k * t := by
          simpa [Bplus, hjk] using hplus j k
        have hm_bd : |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uMinus j k, X i⟫ ^ 2) - vMinus j k| <
            vMinus j k * t := by
          simpa [Bminus, hjk] using hminus j k
        have hvp_hi : vPlus j k ≤ 2 * ε₀⁻¹ := by
          have := (hS.2.1 (uPlus j k)).2
          rw [(hu_dot hjk).1] at this; linarith
        have hvm_hi : vMinus j k ≤ 2 * ε₀⁻¹ := by
          have := (hS.2.1 (uMinus j k)).2
          rw [(hu_dot hjk).2] at this; linarith
        have hpol_X : ∀ i : Fin n,
            X i j * X i k = (1 / 4 : ℝ) * (⟪uPlus j k, X i⟫ ^ 2 - ⟪uMinus j k, X i⟫ ^ 2) := by
          intro i
          have h1 : ⟪uPlus j k, X i⟫ = X i j + X i k := by
            simp [uPlus, inner_add_left, heVec_inner]
          have h2 : ⟪uMinus j k, X i⟫ = X i j - X i k := by
            simp [uMinus, inner_sub_left, heVec_inner]
          rw [h1, h2]; ring
        have hrew : (n : ℝ)⁻¹ * (∑ i : Fin n, X i j * X i k) - S j k =
            (1 / 4 : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uPlus j k, X i⟫ ^ 2) - vPlus j k) -
              (1 / 4 : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uMinus j k, X i⟫ ^ 2) - vMinus j k) := by
          simp_rw [hpol_X, ← Finset.mul_sum, Finset.sum_sub_distrib]
          have hSjk : S j k = (1 / 4 : ℝ) * (vPlus j k - vMinus j k) := by
            linarith [hS_pol j k]
          rw [hSjk]; ring
        rw [hrew]
        calc |(1 / 4 : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uPlus j k, X i⟫ ^ 2) - vPlus j k) -
              (1 / 4 : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uMinus j k, X i⟫ ^ 2) - vMinus j k)|
            ≤ |(1 / 4 : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uPlus j k, X i⟫ ^ 2) - vPlus j k)| +
              |(1 / 4 : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uMinus j k, X i⟫ ^ 2) - vMinus j k)| :=
              abs_sub _ _
          _ = (1 / 4 : ℝ) * |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uPlus j k, X i⟫ ^ 2) - vPlus j k| +
              (1 / 4 : ℝ) * |(n : ℝ)⁻¹ * (∑ i : Fin n, ⟪uMinus j k, X i⟫ ^ 2) - vMinus j k| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          _ ≤ (1 / 4 : ℝ) * (2 * ε₀⁻¹ * t) + (1 / 4 : ℝ) * (2 * ε₀⁻¹ * t) := by
              nlinarith [hp_bd, hm_bd, hvp_hi, hvm_hi]
          _ = ε₀⁻¹ * t := by ring
    have htri : |(n : ℝ)⁻¹ * (∑ i : Fin n, X i j * X i k) -
        ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i k) - S j k| ≤
        |(n : ℝ)⁻¹ * (∑ i : Fin n, X i j * X i k) - S j k| +
        |((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i k)| := by
      have : (n : ℝ)⁻¹ * (∑ i : Fin n, X i j * X i k) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i k) - S j k =
          ((n : ℝ)⁻¹ * (∑ i : Fin n, X i j * X i k) - S j k) -
          ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j) * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i k) := by ring
      rw [this]
      exact abs_sub _ _
    linarith
  -- Measure union bound over `Bad`.
  set E_exp : ℝ := Real.exp (-(n : ℝ) * t ^ 2 / 8)
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have hBdiag_le : ∀ j : Fin p, Pn (Bdiag j) ≤ ENNReal.ofReal (2 * E_exp) := fun j =>
    measure_quad_ge_le hSpsd (eVec j) (by rw [he_S j]; linarith [hSjj_lo j]) ht0 ht1
  have hBplus_le : ∀ j k : Fin p, Pn (Bplus j k) ≤ ENNReal.ofReal (2 * E_exp) := by
    intro j k
    by_cases hjk : j = k
    · simp [Bplus, hjk]
    · simp only [Bplus, hjk, ↓reduceIte]
      have hvp_pos : 0 < vPlus j k := by
        have := (hS.2.1 (uPlus j k)).1; rw [(hu_dot hjk).1] at this; linarith
      exact measure_quad_ge_le hSpsd (uPlus j k) hvp_pos ht0 ht1
  have hBminus_le : ∀ j k : Fin p, Pn (Bminus j k) ≤ ENNReal.ofReal (2 * E_exp) := by
    intro j k
    by_cases hjk : j = k
    · simp [Bminus, hjk]
    · simp only [Bminus, hjk, ↓reduceIte]
      have hvm_pos : 0 < vMinus j k := by
        have := (hS.2.1 (uMinus j k)).1; rw [(hu_dot hjk).2] at this; linarith
      exact measure_quad_ge_le hSpsd (uMinus j k) hvm_pos ht0 ht1
  have hBmean_le : ∀ j : Fin p, Pn (Bmean j) ≤ ENNReal.ofReal (2 * E_exp) := fun j => by
    have h1 := measure_mean_ge_le hn hSpsd j (by linarith [hSjj_lo j]) ht0.le
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have : Real.exp (-(n : ℝ) * t ^ 2 / 2) ≤ E_exp := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ (n : ℝ) * t ^ 2 := by positivity
      linarith
    linarith
  have hUdiag : Pn (⋃ j : Fin p, Bdiag j) ≤ ENNReal.ofReal ((2 * (p : ℝ)) * E_exp) := by
    calc Pn (⋃ j : Fin p, Bdiag j)
        ≤ ∑ j : Fin p, Pn (Bdiag j) := measure_iUnion_fintype_le Pn Bdiag
      _ ≤ ∑ _j : Fin p, ENNReal.ofReal (2 * E_exp) := Finset.sum_le_sum fun j _ => hBdiag_le j
      _ = ENNReal.ofReal ((2 * (p : ℝ)) * E_exp) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
          congr 1; ring
  have hUmean : Pn (⋃ j : Fin p, Bmean j) ≤ ENNReal.ofReal ((2 * (p : ℝ)) * E_exp) := by
    calc Pn (⋃ j : Fin p, Bmean j)
        ≤ ∑ j : Fin p, Pn (Bmean j) := measure_iUnion_fintype_le Pn Bmean
      _ ≤ ∑ _j : Fin p, ENNReal.ofReal (2 * E_exp) := Finset.sum_le_sum fun j _ => hBmean_le j
      _ = ENNReal.ofReal ((2 * (p : ℝ)) * E_exp) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
          congr 1; ring
  have hUplus : Pn (⋃ j : Fin p, ⋃ k : Fin p, Bplus j k) ≤
      ENNReal.ofReal ((2 * (p : ℝ) ^ 2) * E_exp) := by
    calc Pn (⋃ j : Fin p, ⋃ k : Fin p, Bplus j k)
        ≤ ∑ j : Fin p, Pn (⋃ k : Fin p, Bplus j k) := measure_iUnion_fintype_le Pn _
      _ ≤ ∑ j : Fin p, ∑ k : Fin p, Pn (Bplus j k) :=
          Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le Pn _
      _ ≤ ∑ _j : Fin p, ∑ _k : Fin p, ENNReal.ofReal (2 * E_exp) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hBplus_le j k
      _ = ENNReal.ofReal ((2 * (p : ℝ) ^ 2) * E_exp) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
          congr 1; ring
  have hUminus : Pn (⋃ j : Fin p, ⋃ k : Fin p, Bminus j k) ≤
      ENNReal.ofReal ((2 * (p : ℝ) ^ 2) * E_exp) := by
    calc Pn (⋃ j : Fin p, ⋃ k : Fin p, Bminus j k)
        ≤ ∑ j : Fin p, Pn (⋃ k : Fin p, Bminus j k) := measure_iUnion_fintype_le Pn _
      _ ≤ ∑ j : Fin p, ∑ k : Fin p, Pn (Bminus j k) :=
          Finset.sum_le_sum fun j _ => measure_iUnion_fintype_le Pn _
      _ ≤ ∑ _j : Fin p, ∑ _k : Fin p, ENNReal.ofReal (2 * E_exp) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hBminus_le j k
      _ = ENNReal.ofReal ((2 * (p : ℝ) ^ 2) * E_exp) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg p),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
          congr 1; ring
  have hp_le_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (p : ℕ) ≤ p ^ 2 := by nlinarith
    exact_mod_cast this
  calc Pn {X | ∃ j k : Fin p,
          2 * ε₀⁻¹ * t <
            |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i l => X i l))ᵀ *
              PCA.center (Matrix.of fun i l => X i l)) - S) j k|}
      ≤ Pn Bad := measure_mono hsub
    _ ≤ Pn (⋃ j : Fin p, Bdiag j) + Pn (⋃ j : Fin p, ⋃ k : Fin p, Bplus j k) +
          Pn (⋃ j : Fin p, ⋃ k : Fin p, Bminus j k) + Pn (⋃ j : Fin p, Bmean j) := by
        calc Pn Bad
            ≤ Pn ((⋃ j, Bdiag j) ∪ (⋃ j, ⋃ k, Bplus j k) ∪ (⋃ j, ⋃ k, Bminus j k)) +
                Pn (⋃ j, Bmean j) := measure_union_le _ _
          _ ≤ Pn ((⋃ j, Bdiag j) ∪ (⋃ j, ⋃ k, Bplus j k)) +
                Pn (⋃ j, ⋃ k, Bminus j k) + Pn (⋃ j, Bmean j) := by
                gcongr; exact measure_union_le _ _
          _ ≤ Pn (⋃ j, Bdiag j) + Pn (⋃ j, ⋃ k, Bplus j k) +
                Pn (⋃ j, ⋃ k, Bminus j k) + Pn (⋃ j, Bmean j) := by
                gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal ((2 * (p : ℝ)) * E_exp) + ENNReal.ofReal ((2 * (p : ℝ) ^ 2) * E_exp) +
          ENNReal.ofReal ((2 * (p : ℝ) ^ 2) * E_exp) + ENNReal.ofReal ((2 * (p : ℝ)) * E_exp) := by
        gcongr
    _ = ENNReal.ofReal ((4 * (p : ℝ) ^ 2 + 4 * (p : ℝ)) * E_exp) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ((8 * (p : ℝ) ^ 2) * E_exp) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [hE_pos]

/-! ### Section 4: Main theorem (Bickel and Levina, 2008, Theorem 1) -/

/-- **Bickel–Levina rate for the banded sample covariance** (P. J. Bickel and E. Levina,
*Ann. Statist.* 36 (2008), Theorem 1). -/
theorem banded_sampleCovariance_rate (p : ℕ → ℕ) (hp : ∀ n, 2 ≤ p n)
    (hlog : Tendsto (fun n : ℕ => Real.log (p n) / n) atTop (𝓝 0))
    {ε₀ α C : ℝ} (hε₀ : 0 < ε₀) (hα : 0 < α) (hC : 0 < C) :
    ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ S ∈ bandableClass (p := p n) ε₀ α C,
      (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
          {X | K * (Real.log (p n) / n) ^ (α / (2 * (α + 1))) <
            ‖band ⌈(Real.log (p n) / n) ^ (-1 / (2 * (α + 1)))⌉₊
                ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j => X i j))ᵀ *
                  PCA.center (Matrix.of fun i j => X i j))) - S‖} ≤ ENNReal.ofReal η ∧
      (Measure.pi fun _ : Fin n => multivariateGaussian 0 S)
          {X | K * (Real.log (p n) / n) ^ (α / (2 * (α + 1))) <
            ‖(band ⌈(Real.log (p n) / n) ^ (-1 / (2 * (α + 1)))⌉₊
                ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i j => X i j))ᵀ *
                  PCA.center (Matrix.of fun i j => X i j))))⁻¹ - S⁻¹‖} ≤ ENNReal.ofReal η := by
  intro η hη
  -- Choose threshold constant `c₁` so `8 p² exp(-n t² / 8) ≤ η` for all `p ≥ 2`.
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₁ : ℝ := Real.sqrt (8 * (2 + Real.log (8 / η + 1) / Real.log 2))
  have hc₁_sq : c₁ ^ 2 = 8 * (2 + Real.log (8 / η + 1) / Real.log 2) := by
    refine Real.sq_sqrt ?_
    have hlog_pos : 0 < Real.log (8 / η + 1) :=
      Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hη])
    positivity
  have hc₁_pos : 0 < c₁ := by
    refine Real.sqrt_pos.mpr ?_
    have hlog_pos : 0 < Real.log (8 / η + 1) :=
      Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hη])
    positivity
  set K₁ : ℝ := C + 10 * ε₀⁻¹ * c₁ + 1
  have hK₁_pos : 0 < K₁ := by positivity
  set K : ℝ := max K₁ (2 * ε₀⁻¹ ^ 2 * K₁)
  -- Find `N` such that for all `n ≥ N`: `1 ≤ n`, `a_n < 1`, `c₁ √a_n < 1`, and `K₁ r_n ≤ ε₀ / 2`.
  have hpow_pos : 0 < α / (2 * (α + 1)) := by positivity
  have hr_lim : Tendsto (fun n : ℕ => (Real.log (p n) / n) ^ (α / (2 * (α + 1)))) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (α / (2 * (α + 1)))) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr hpow_pos.le)
    have h0 : (0 : ℝ) ^ (α / (2 * (α + 1))) = 0 := Real.zero_rpow hpow_pos.ne'
    simpa [Function.comp_def, h0] using hcont.tendsto.comp hlog
  have hev1 : ∀ᶠ n : ℕ in atTop, Real.log (p n) / n < 1 :=
    hlog.eventually (gt_mem_nhds one_pos)
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.log (p n) / n < c₁⁻¹ ^ 2 :=
    hlog.eventually (gt_mem_nhds (by positivity))
  have hev3 : ∀ᶠ n : ℕ in atTop,
      (Real.log (p n) / n) ^ (α / (2 * (α + 1))) < ε₀ / (2 * K₁) :=
    hr_lim.eventually (gt_mem_nhds (by positivity))
  have hev_all :=
    ((eventually_ge_atTop (1 : ℕ)).and (hev1.and (hev2.and hev3)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨K, N, fun n hn S hS => ?_⟩
  obtain ⟨hn1, ha_lt1, ha_ltc, hr_small⟩ := hN n hn
  have hn_pos : 0 < n := hn1
  have hpn_ge2 : (2 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hp n
  have hlogp_ge : Real.log 2 ≤ Real.log (p n) := Real.log_le_log (by norm_num) hpn_ge2
  have hlogp_pos : 0 < Real.log (p n) := lt_of_lt_of_le hlog2 hlogp_ge
  set a : ℝ := Real.log (p n) / n
  have ha_pos : 0 < a := div_pos hlogp_pos (Nat.cast_pos.mpr hn_pos)
  set r : ℝ := a ^ (α / (2 * (α + 1)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ha_pos _
  set t : ℝ := c₁ * Real.sqrt a
  have ht0 : 0 < t := mul_pos hc₁_pos (Real.sqrt_pos.mpr ha_pos)
  have ht1 : t < 1 := by
    have hsq : Real.sqrt a < c₁⁻¹ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hc₁_pos.le)]
      exact Real.sqrt_lt_sqrt ha_pos.le ha_ltc
    calc t = c₁ * Real.sqrt a := rfl
      _ < c₁ * c₁⁻¹ := mul_lt_mul_of_pos_left hsq hc₁_pos
      _ = 1 := mul_inv_cancel₀ hc₁_pos.ne'
  set u_band : ℝ := a ^ (-1 / (2 * (α + 1)))
  have hu_ge1 : 1 ≤ u_band := by
    have hexp_neg : -1 / (2 * (α + 1)) ≤ 0 := by
      have : 0 < 2 * (α + 1) := by positivity
      linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) this]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha_pos ha_lt1.le hexp_neg
  set k : ℕ := ⌈u_band⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by linarith)
  have hu_le_k : u_band ≤ (k : ℝ) := Nat.le_ceil u_band
  have hk_le_2u : (k : ℝ) ≤ 2 * u_band := by
    have hlt : (k : ℝ) < u_band + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hbias : C * (k : ℝ) ^ (-α) ≤ C * r := by
    have h1 : (k : ℝ) ^ (-α) ≤ u_band ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hu_le_k (neg_nonpos.mpr hα.le)
    have h2 : u_band ^ (-α) = r := by
      simp only [u_band, r, ← Real.rpow_mul ha_pos.le]
      congr 1; field_simp [show (α + 1 : ℝ) ≠ 0 by positivity]
    rw [h2] at h1
    exact mul_le_mul_of_nonneg_left h1 hC.le
  have hvar_coeff : (2 * (k : ℝ) + 1) * (2 * ε₀⁻¹ * t) ≤ 10 * ε₀⁻¹ * c₁ * r := by
    have h2k : 2 * (k : ℝ) + 1 ≤ 5 * u_band := by linarith
    have hur : u_band * Real.sqrt a = r := by
      rw [Real.sqrt_eq_rpow]
      simp only [u_band, r, ← Real.rpow_add ha_pos]
      congr 1; field_simp [show (α + 1 : ℝ) ≠ 0 by positivity]; ring
    calc (2 * (k : ℝ) + 1) * (2 * ε₀⁻¹ * t)
        ≤ (5 * u_band) * (2 * ε₀⁻¹ * (c₁ * Real.sqrt a)) :=
          mul_le_mul_of_nonneg_right h2k (by positivity)
      _ = 10 * ε₀⁻¹ * c₁ * (u_band * Real.sqrt a) := by ring
      _ = 10 * ε₀⁻¹ * c₁ * r := by rw [hur]
  -- Entrywise bad event has probability ≤ `η`.
  set BadE : Set (Fin n → EuclideanSpace ℝ (Fin (p n))) :=
    {X | ∃ j l : Fin (p n),
      2 * ε₀⁻¹ * t <
        |((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i m => X i m))ᵀ *
          PCA.center (Matrix.of fun i m => X i m)) - S) j l|}
  have hBad_prob : (Measure.pi fun _ : Fin n => multivariateGaussian 0 S) BadE ≤
      ENNReal.ofReal η := by
    have h1 := measure_entrywise_sampleCov_sub_ge_le hn_pos hε₀ hS ht0 ht1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp_eq : -(n : ℝ) * t ^ 2 / 8 =
        -(2 * Real.log (p n) + (Real.log (8 / η + 1) / Real.log 2) * Real.log (p n)) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have ht_sq : t ^ 2 = c₁ ^ 2 * a := by
        simp only [t, mul_pow, Real.sq_sqrt ha_pos.le]
      rw [ht_sq, hc₁_sq]
      simp only [a]
      field_simp [hn_ne]
    have hlog_ge : Real.log (8 / η + 1) ≤ (Real.log (8 / η + 1) / Real.log 2) * Real.log (p n) := by
      have hlog_nn : 0 ≤ Real.log (8 / η + 1) :=
        Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hη])
      have h1 : 1 ≤ Real.log (p n) / Real.log 2 := (one_le_div hlog2).mpr hlogp_ge
      calc Real.log (8 / η + 1) = Real.log (8 / η + 1) * 1 := (mul_one _).symm
        _ ≤ Real.log (8 / η + 1) * (Real.log (p n) / Real.log 2) :=
            mul_le_mul_of_nonneg_left h1 hlog_nn
        _ = (Real.log (8 / η + 1) / Real.log 2) * Real.log (p n) := by ring
    have hexp_le : Real.exp (-(n : ℝ) * t ^ 2 / 8) ≤ ((p n : ℝ) ^ 2)⁻¹ * (η / 8) := by
      rw [hexp_eq]
      have harg : -(2 * Real.log (p n) + (Real.log (8 / η + 1) / Real.log 2) * Real.log (p n)) ≤
          -(2 * Real.log (p n)) + -(Real.log (8 / η)) := by
        have hlt_log : Real.log (8 / η) ≤ Real.log (8 / η + 1) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith
      calc Real.exp (-(2 * Real.log (p n) +
              (Real.log (8 / η + 1) / Real.log 2) * Real.log (p n)))
          ≤ Real.exp (-(2 * Real.log (p n)) + -(Real.log (8 / η))) := Real.exp_le_exp.mpr harg
        _ = Real.exp (-(2 * Real.log (p n))) * Real.exp (-(Real.log (8 / η))) := Real.exp_add _ _
        _ = ((p n : ℝ) ^ 2)⁻¹ * (η / 8) := by
            rw [Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity)]
            have hp_pos : (0 : ℝ) < p n := by linarith
            have h2 : Real.exp (2 * Real.log (p n)) = (p n : ℝ) ^ 2 := by
              rw [show 2 * Real.log (p n) = Real.log (p n) + Real.log (p n) by ring,
                Real.exp_add, Real.exp_log hp_pos, sq]
            rw [h2, inv_div]
    have hp_ne : (p n : ℝ) ^ 2 ≠ 0 := by positivity
    calc 8 * (p n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * t ^ 2 / 8)
        ≤ 8 * (p n : ℝ) ^ 2 * (((p n : ℝ) ^ 2)⁻¹ * (η / 8)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = η := by field_simp [hp_ne]
  -- On `BadEᶜ`, both `‖B_k(Σ̂) - S‖ ≤ K r` and `‖B_k(Σ̂)⁻¹ - S⁻¹‖ ≤ K r`.
  have hgood : ∀ X ∉ BadE,
      ‖band k ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i m => X i m))ᵀ *
          PCA.center (Matrix.of fun i m => X i m))) - S‖ ≤ K₁ * r := by
    intro X hX
    simp only [BadE, Set.mem_ofPred_eq, not_exists, not_lt] at hX
    set Shat := (n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i m => X i m))ᵀ *
      PCA.center (Matrix.of fun i m => X i m))
    have hvar_bd : ‖band k (Shat - S)‖ ≤ (2 * (k : ℝ) + 1) * (2 * ε₀⁻¹ * t) :=
      norm_band_le k (by positivity) hX
    have hbias_bd : ‖band k S - S‖ ≤ C * (k : ℝ) ^ (-α) :=
      norm_band_sub_le_of_mem_bandableClass hC.le hS hk_pos
    have htri : ‖band k Shat - S‖ ≤ ‖band k (Shat - S)‖ + ‖band k S - S‖ := by
      have : band k Shat - S = band k (Shat - S) + (band k S - S) := by
        rw [← band_sub]; abel
      rw [this]
      exact norm_add_le _ _
    have h1 : ‖band k Shat - S‖ ≤ (C + 10 * ε₀⁻¹ * c₁) * r := by linarith
    calc ‖band k Shat - S‖ ≤ (C + 10 * ε₀⁻¹ * c₁) * r := h1
      _ ≤ K₁ * r := by simp only [K₁]; nlinarith [hr_pos]
  refine ⟨?_, ?_⟩
  · refine (measure_mono ?_).trans hBad_prob
    intro X hX
    by_contra hnot
    have h1 := hgood X hnot
    have hK1 : K₁ * r ≤ K * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr_pos.le
    simp only [Set.mem_ofPred_eq] at hX
    linarith
  · refine (measure_mono ?_).trans hBad_prob
    intro X hX
    by_contra hnot
    have h1 := hgood X hnot
    have hsmall : ‖band k ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i m => X i m))ᵀ *
        PCA.center (Matrix.of fun i m => X i m))) - S‖ ≤ ε₀ / 2 := by
      have hK1r : K₁ * r < ε₀ / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K₁)).mp hr_small
        linarith
      linarith
    have hinv_bd := norm_inv_sub_inv_le hε₀ (fun x => (hS.2.1 x).1) hsmall
    have h2 : ‖(band k ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i m => X i m))ᵀ *
        PCA.center (Matrix.of fun i m => X i m))))⁻¹ - S⁻¹‖ ≤ (2 * ε₀⁻¹ ^ 2 * K₁) * r := by
      calc _ ≤ 2 * ε₀⁻¹ ^ 2 * ‖band k ((n : ℝ)⁻¹ • ((PCA.center (Matrix.of fun i m => X i m))ᵀ *
                PCA.center (Matrix.of fun i m => X i m))) - S‖ := hinv_bd
        _ ≤ 2 * ε₀⁻¹ ^ 2 * (K₁ * r) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * ε₀⁻¹ ^ 2 * K₁) * r := by ring
    have hK2 : (2 * ε₀⁻¹ ^ 2 * K₁) * r ≤ K * r :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hr_pos.le
    simp only [Set.mem_ofPred_eq] at hX
    linarith

end MathlibExt.Probability.Statistics.CovarianceBandingRate
