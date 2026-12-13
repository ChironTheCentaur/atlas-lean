/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coordinate moments and a norm lower bound for the almost Mathieu operator

For the almost Mathieu operator `H_{α, λ, θ}` on `ℓ²(ℤ, ℂ)` and the coordinate basis vectors
`δ_k`, this file computes the site matrix elements `⟪δ_k, H δ_k⟫` and `⟪δ_k, H² δ_k⟫`, averages
them over the phase `θ ∈ [0, 1]`, and derives an operator-norm lower bound.

## Main results

* `basisVec` : the coordinate basis vector `δ_k ∈ ℓ²(ℤ, ℂ)`.
* `almostMathieuCLM_basisVec` : `H δ_k = δ_{k - 1} + δ_{k + 1} + V(k) δ_k`.
* `inner_basisVec_almostMathieuCLM_basisVec` : `⟪δ_k, H δ_k⟫ = V(k)`.
* `norm_sq_almostMathieuCLM_basisVec` : `‖H δ_k‖ ^ 2 = 2 + V(k) ^ 2`.
* `re_inner_basisVec_almostMathieuCLM_sq` : `Re ⟪δ_k, H² δ_k⟫ = 2 + V(k) ^ 2`.
* `integral_re_inner_basisVec_almostMathieuCLM` : `∫₀¹ Re ⟪δ_k, H_θ δ_k⟫ dθ = 0`.
* `integral_re_inner_basisVec_almostMathieuCLM_sq` : `∫₀¹ Re ⟪δ_k, H_θ² δ_k⟫ dθ = 2 + 2 λ²`.
* `exists_norm_sq_ge_of_phase` : some phase `θ ∈ [0, 1]` has `2 + 2 λ² ≤ ‖H_θ‖ ^ 2`.
* `sqrt_two_add_two_sq_le_norm_of_irrational` : for irrational `α`, every phase has
  `√(2 + 2 λ²) ≤ ‖H_θ‖`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Set
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal NNReal

section BasisVectors

/-- The coordinate basis vector `δ_k ∈ ℓ²(ℤ, ℂ)`. -/
noncomputable def basisVec (k : ℤ) : EllTwo := lp.single 2 k (1 : ℂ)

theorem basisVec_apply (k n : ℤ) : basisVec k n = if n = k then 1 else 0 := by
  rw [basisVec, lp.single_apply, Pi.single_apply]

theorem norm_basisVec (k : ℤ) : ‖basisVec k‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num), norm_one]

theorem inner_basisVec (j k : ℤ) :
    ⟪basisVec j, basisVec k⟫_ℂ = if j = k then 1 else 0 := by
  have h : ⟪basisVec j, basisVec k⟫_ℂ = ⟪(1 : ℂ), basisVec k j⟫_ℂ :=
    lp.inner_single_left j (1 : ℂ) (basisVec k)
  rw [h, basisVec_apply]
  split_ifs <;> simp

/-- The almost Mathieu operator maps `δ_k` to `δ_{k - 1} + δ_{k + 1} + V(k) δ_k`. -/
theorem almostMathieuCLM_basisVec (α coupling θ : ℝ) (k : ℤ) :
    almostMathieuCLM α coupling θ (basisVec k) =
      basisVec (k - 1) + basisVec (k + 1) +
        ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) • basisVec k := by
  apply lp.ext
  funext n
  rw [almostMathieuCLM_apply, ← almostMathieuPotential]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    basisVec_apply]
  by_cases h0 : n = k
  · subst h0
    have h1 : n + 1 ≠ n := by omega
    have h2 : n - 1 ≠ n := by omega
    have h3 : n ≠ n - 1 := by omega
    have h4 : n ≠ n + 1 := by omega
    simp only [h1, h2, h3, h4, ite_true, ite_false]
  · have h5 : (n + 1 = k) ↔ (n = k - 1) := by omega
    have h6 : (n - 1 = k) ↔ (n = k + 1) := by omega
    simp only [h0, h5, h6, ite_false, mul_zero]

theorem inner_basisVec_almostMathieuCLM_basisVec (α coupling θ : ℝ) (k : ℤ) :
    ⟪basisVec k, almostMathieuCLM α coupling θ (basisVec k)⟫_ℂ =
      (almostMathieuPotential α coupling θ k : ℂ) := by
  have h1 : k ≠ k - 1 := by omega
  have h2 : k ≠ k + 1 := by omega
  rw [almostMathieuCLM_basisVec, inner_add_right, inner_add_right, inner_smul_right,
    inner_basisVec, inner_basisVec, inner_basisVec]
  simp only [h1, h2, ite_true, ite_false, mul_one, zero_add]

theorem norm_sq_almostMathieuCLM_basisVec (α coupling θ : ℝ) (k : ℤ) :
    ‖almostMathieuCLM α coupling θ (basisVec k)‖ ^ 2 =
      2 + (almostMathieuPotential α coupling θ k) ^ 2 := by
  have h1 : k - 1 ≠ k + 1 := by omega
  have h2 : k - 1 ≠ k := by omega
  have h3 : k + 1 ≠ k := by omega
  have hxy : ⟪basisVec (k - 1), basisVec (k + 1)⟫_ℂ = 0 := by
    rw [inner_basisVec]
    simp only [h1, ite_false]
  have hxz : ⟪basisVec (k - 1) + basisVec (k + 1),
      ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) • basisVec k⟫_ℂ = 0 := by
    rw [inner_add_left, inner_smul_right, inner_smul_right, inner_basisVec, inner_basisVec]
    simp only [h2, h3, ite_false, mul_zero, add_zero]
  rw [almostMathieuCLM_basisVec, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxz,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hxy, norm_smul, norm_basisVec,
    norm_basisVec, norm_basisVec, Complex.norm_real, Real.norm_eq_abs]
  simp only [mul_one, abs_mul_abs_self]
  ring

theorem re_inner_basisVec_almostMathieuCLM_sq (α coupling θ : ℝ) (k : ℤ) :
    Complex.re ⟪basisVec k, (almostMathieuCLM α coupling θ ^ 2) (basisVec k)⟫_ℂ =
      2 + (almostMathieuPotential α coupling θ k) ^ 2 := by
  have hpow : (almostMathieuCLM α coupling θ ^ 2) (basisVec k) =
      almostMathieuCLM α coupling θ (almostMathieuCLM α coupling θ (basisVec k)) := by
    rw [pow_two]
    rfl
  have hsym : ⟪almostMathieuCLM α coupling θ (basisVec k),
      almostMathieuCLM α coupling θ (basisVec k)⟫_ℂ =
      ⟪basisVec k, almostMathieuCLM α coupling θ
        (almostMathieuCLM α coupling θ (basisVec k))⟫_ℂ :=
    (isSelfAdjoint_almostMathieuCLM α coupling θ).isSymmetric _ _
  rw [hpow, ← hsym]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans
    (norm_sq_almostMathieuCLM_basisVec α coupling θ k)

end BasisVectors

section PhaseAverages

private theorem integral_comp_two_pi_add (f : ℝ → ℝ) (x : ℝ) :
    ∫ θ in (0 : ℝ)..1, f (2 * Real.pi * (θ + x)) =
      (2 * Real.pi)⁻¹ * ∫ t in 2 * Real.pi * x..2 * Real.pi * x + 2 * Real.pi, f t := by
  have hc : 2 * Real.pi ≠ 0 := by positivity
  have hfun : (fun θ : ℝ => f (2 * Real.pi * (θ + x))) =
      fun θ : ℝ => f (2 * Real.pi * θ + 2 * Real.pi * x) := by
    funext θ
    rw [mul_add]
  rw [hfun, intervalIntegral.integral_comp_mul_add f hc, smul_eq_mul, mul_zero, zero_add,
    mul_one, add_comm (2 * Real.pi) (2 * Real.pi * x)]

theorem integral_cos_two_pi_add (x : ℝ) :
    ∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (θ + x)) = 0 := by
  rw [integral_comp_two_pi_add Real.cos x, integral_cos, Real.sin_add_two_pi, sub_self,
    mul_zero]

theorem integral_cos_two_pi_add_sq (x : ℝ) :
    ∫ θ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (θ + x)) ^ 2 = 1 / 2 := by
  rw [integral_comp_two_pi_add (fun t => Real.cos t ^ 2) x, integral_cos_sq,
    Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem integral_re_inner_basisVec_almostMathieuCLM (α coupling : ℝ) (k : ℤ) :
    ∫ θ in (0 : ℝ)..1,
        Complex.re ⟪basisVec k, almostMathieuCLM α coupling θ (basisVec k)⟫_ℂ = 0 := by
  simp only [inner_basisVec_almostMathieuCLM_basisVec, Complex.ofReal_re,
    almostMathieuPotential]
  rw [intervalIntegral.integral_const_mul, integral_cos_two_pi_add, mul_zero]

theorem integral_re_inner_basisVec_almostMathieuCLM_sq (α coupling : ℝ) (k : ℤ) :
    ∫ θ in (0 : ℝ)..1,
        Complex.re ⟪basisVec k, (almostMathieuCLM α coupling θ ^ 2) (basisVec k)⟫_ℂ =
      2 + 2 * coupling ^ 2 := by
  have hfun : (fun θ : ℝ =>
      Complex.re ⟪basisVec k, (almostMathieuCLM α coupling θ ^ 2) (basisVec k)⟫_ℂ) =
      fun θ : ℝ => 2 + 4 * coupling ^ 2 * Real.cos (2 * Real.pi * (θ + (k : ℝ) * α)) ^ 2 := by
    funext θ
    rw [re_inner_basisVec_almostMathieuCLM_sq, almostMathieuPotential]
    ring
  have hint : IntervalIntegrable
      (fun θ : ℝ => 4 * coupling ^ 2 * Real.cos (2 * Real.pi * (θ + (k : ℝ) * α)) ^ 2)
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ =>
      4 * coupling ^ 2 * Real.cos (2 * Real.pi * (θ + (k : ℝ) * α)) ^ 2).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_add_sq, smul_eq_mul]
  ring

end PhaseAverages

section NormLowerBound

theorem exists_norm_sq_ge_of_phase (α coupling : ℝ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, 2 + 2 * coupling ^ 2 ≤ ‖almostMathieuCLM α coupling θ‖ ^ 2 := by
  let g : ℝ → ℝ := fun θ => 2 + almostMathieuPotential α coupling θ 0 ^ 2
  have hgc : Continuous g := by
    simp only [g, almostMathieuPotential]
    fun_prop
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hgc.continuousOn
  have hint : ∫ θ in (0 : ℝ)..1, g θ = 2 + 2 * coupling ^ 2 := by
    rw [← integral_re_inner_basisVec_almostMathieuCLM_sq α coupling 0]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [g, re_inner_basisVec_almostMathieuCLM_sq]
  have hle : ∫ θ in (0 : ℝ)..1, g θ ≤ ∫ _θ in (0 : ℝ)..1, g θ₀ :=
    intervalIntegral.integral_mono_on zero_le_one (hgc.intervalIntegrable _ _)
      intervalIntegrable_const fun θ hθ => isMaxOn_iff.mp hmax θ hθ
  rw [hint, intervalIntegral.integral_const, sub_zero, one_smul] at hle
  have hop : ‖almostMathieuCLM α coupling θ₀ (basisVec 0)‖ ≤
      ‖almostMathieuCLM α coupling θ₀‖ := by
    have h := (almostMathieuCLM α coupling θ₀).le_opNorm (basisVec 0)
    rwa [norm_basisVec, mul_one] at h
  refine ⟨θ₀, hθ₀, ?_⟩
  calc
    2 + 2 * coupling ^ 2 ≤ g θ₀ := hle
    _ = ‖almostMathieuCLM α coupling θ₀ (basisVec 0)‖ ^ 2 :=
      (norm_sq_almostMathieuCLM_basisVec α coupling θ₀ 0).symm
    _ ≤ ‖almostMathieuCLM α coupling θ₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2

/-- For irrational frequency the operator norm of `H_{α, λ, θ}` does not depend on `θ`. -/
theorem norm_almostMathieuCLM_eq_of_irrational {α : ℝ} (hα : Irrational α)
    (coupling θ₁ θ₂ : ℝ) :
    ‖almostMathieuCLM α coupling θ₁‖ = ‖almostMathieuCLM α coupling θ₂‖ := by
  have hrad : spectralRadius ℂ (almostMathieuCLM α coupling θ₁) =
      spectralRadius ℂ (almostMathieuCLM α coupling θ₂) := by
    unfold spectralRadius
    rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero,
      spectrum_almostMathieuCLM_eq_of_irrational hα coupling θ₁ θ₂]
  rw [(isSelfAdjoint_almostMathieuCLM α coupling θ₁).spectralRadius_eq_nnNorm,
    (isSelfAdjoint_almostMathieuCLM α coupling θ₂).spectralRadius_eq_nnNorm,
    ENNReal.coe_inj] at hrad
  rw [← coe_nnNorm, hrad, coe_nnNorm]

theorem sqrt_two_add_two_sq_le_norm_of_irrational {α : ℝ} (hα : Irrational α)
    (coupling θ : ℝ) :
    Real.sqrt (2 + 2 * coupling ^ 2) ≤ ‖almostMathieuCLM α coupling θ‖ := by
  obtain ⟨θ₀, -, hθ₀⟩ := exists_norm_sq_ge_of_phase α coupling
  rw [norm_almostMathieuCLM_eq_of_irrational hα coupling θ θ₀]
  calc
    Real.sqrt (2 + 2 * coupling ^ 2) ≤ Real.sqrt (‖almostMathieuCLM α coupling θ₀‖ ^ 2) :=
      Real.sqrt_le_sqrt hθ₀
    _ = ‖almostMathieuCLM α coupling θ₀‖ := Real.sqrt_sq (norm_nonneg _)

end NormLowerBound

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
