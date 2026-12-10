/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Viazovska's dimension-8 modular-form kernels and radial Fourier ±1 eigenfunctions

This file formalizes M. Viazovska's construction (Ann. of Math. 185 (2017), 991–1015,
arXiv:1603.04246) of the modular-form kernels and radial Fourier `±1` eigenfunctions `a`, `b`
on `ℝ⁸`, together with the optimal Cohn–Elkies magic function for the `E₈` sphere packing.
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane FourierTransform SchwartzMap

noncomputable section

namespace MathlibExt.Analysis.Fourier.ViazovskaDimEight

@[expose] public section

/-! ### Section 1: Jacobi theta constants `θ₂`, `θ₃`, `θ₄` and classical modular identities -/

/-- Jacobi's Thetanullwert `θ₃(z) = ∑_{n ∈ ℤ} exp(π i n² z)` on the upper half-plane. -/
def theta3 (z : ℍ) : ℂ := jacobiTheta (z : ℂ)

/-- Jacobi's Thetanullwert `θ₄(z) = ∑_{n ∈ ℤ} (-1)^n exp(π i n² z)` on the upper half-plane. -/
def theta4 (z : ℍ) : ℂ := jacobiTheta₂ (1 / 2 : ℂ) (z : ℂ)

/-- Jacobi's Thetanullwert `θ₂(z) = ∑_{n ∈ ℤ} exp(π i (n + 1/2)² z)` on the upper half-plane. -/
def theta2 (z : ℍ) : ℂ := cexp (π * I * (z : ℂ) / 4) * jacobiTheta₂ ((z : ℂ) / 2) (z : ℂ)

/-- Series representation of `θ₃`. -/
theorem theta3_eq_tsum (z : ℍ) :
    theta3 z = ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * (z : ℂ)) := rfl

/-- Series representation of `θ₄`. -/
theorem theta4_eq_tsum (z : ℍ) :
    theta4 z = ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * (z : ℂ)) := by
  unfold theta4 jacobiTheta₂ jacobiTheta₂_term
  refine tsum_congr fun n => ?_
  rw [Complex.exp_add]
  congr 1
  have h1 : 2 * (π : ℂ) * I * (n : ℂ) * (1 / 2 : ℂ) = (n : ℤ) * (π * I) := by ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Series representation of `θ₂`. -/
theorem theta2_eq_tsum (z : ℍ) :
    theta2 z = ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) := by
  unfold theta2 jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma theta3_mdifferentiable : MDiff theta3 :=
  mdifferentiable_jacobiTheta

private lemma theta4_mdifferentiable : MDiff theta4 :=
  fun z => (differentiableAt_jacobiTheta₂_snd (1 / 2) z.2).mdifferentiableAt.comp z
    z.mdifferentiable_coe

private lemma theta2_mdifferentiable : MDiff theta2 := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w : ℂ => cexp (π * I * w / 4)) (z : ℂ) := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta₂ (w / 2) w) (z : ℂ) := by
    have hf := hasFDerivAt_jacobiTheta₂ ((z : ℂ) / 2) z.2
    have hdiv : HasFDerivAt (fun w : ℂ => w / 2)
        ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) (z : ℂ) := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_id (z : ℂ)).const_mul (2 : ℂ)⁻¹
    have hg : HasFDerivAt (fun w : ℂ => (w / 2, w))
        (((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) (z : ℂ) :=
      hdiv.prodMk (hasFDerivAt_id (z : ℂ))
    have hcomp := HasFDerivAt.comp (f := fun w : ℂ => (w / 2, w)) (z : ℂ) hf hg
    exact hcomp.differentiableAt
  exact (h1.mul h2).mdifferentiableAt.comp z z.mdifferentiable_coe

/-- Translation `θ₃(z + 1) = θ₄(z)`. -/
theorem theta3_vadd_one (z : ℍ) : theta3 ((1 : ℝ) +ᵥ z) = theta4 z := by
  rw [theta3_eq_tsum, theta4_eq_tsum]
  refine tsum_congr fun n => ?_
  have hz : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = 1 + (z : ℂ) := by simp [UpperHalfPlane.coe_vadd]
  rw [hz, mul_add, Complex.exp_add, mul_one]
  congr 1
  have h1 : (π : ℂ) * I * (n : ℂ) ^ 2 = ((n ^ 2 : ℤ) : ℂ) * (π * I) := by push_cast; ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hev : ∀ m : ℤ, (-1 : ℂ) ^ (2 * m) = 1 := fun m => by
    rw [zpow_mul]; norm_num
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    have h3 : k + k = 2 * k := by ring
    rw [h2, h3, hev, hev]
  · have h2 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    rw [h2, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), hev, hev]

/-- Translation `θ₄(z + 1) = θ₃(z)`. -/
theorem theta4_vadd_one (z : ℍ) : theta4 ((1 : ℝ) +ᵥ z) = theta3 z := by
  rw [← theta3_vadd_one, vadd_vadd]
  have h : (1 : ℝ) + 1 = (2 : ℝ) := by norm_num
  rw [h]
  unfold theta3
  have hz : (((2 : ℝ) +ᵥ z : ℍ) : ℂ) = 2 + (z : ℂ) := by simp [UpperHalfPlane.coe_vadd]
  rw [hz, jacobiTheta_two_add]

/-- Translation `θ₂(z + 1) = exp(π i / 4) θ₂(z)`. -/
theorem theta2_vadd_one (z : ℍ) :
    theta2 ((1 : ℝ) +ᵥ z) = cexp (π * I / 4) * theta2 z := by
  rw [theta2_eq_tsum, theta2_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hz : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = 1 + (z : ℂ) := by simp [UpperHalfPlane.coe_vadd]
  rw [hz, ← Complex.exp_add]
  have hsplit : (π : ℂ) * I * ((n : ℂ) + 1 / 2) ^ 2 * (1 + (z : ℂ)) =
      ((n * (n + 1) : ℤ) : ℂ) * (π * I) +
        (π * I / 4 + π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have heven : Even (n * (n + 1)) := Int.even_mul_succ_self n
  obtain ⟨k, hk⟩ := heven
  have h2 : n * (n + 1) = 2 * k := by omega
  rw [h2, zpow_mul]
  norm_num

/-- Translation of the fourth power `θ₂(z + 1)⁴ = -θ₂(z)⁴`. -/
theorem theta2_pow_four_vadd_one (z : ℍ) :
    theta2 ((1 : ℝ) +ᵥ z) ^ 4 = -(theta2 z ^ 4) := by
  rw [theta2_vadd_one, mul_pow, ← Complex.exp_nat_mul]
  have h : (4 : ℕ) * ((π : ℂ) * I / 4) = π * I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]
  ring

private lemma cpow_half_pow_four_neg_I_mul (z : ℍ) :
    ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 = -(z : ℂ) ^ 2 := by
  have hne : -I * (z : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero
  have hsq : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * (z : ℂ) := by
    rw [sq, ← Complex.cpow_add _ _ hne]
    norm_num
  calc ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 4
      = (((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by ring
    _ = (-I * (z : ℂ)) ^ 2 := by rw [hsq]
    _ = -(z : ℂ) ^ 2 := by ring_nf; simp

/-- Inversion `θ₃(-1/z)⁴ = -z² θ₃(z)⁴`. -/
theorem theta3_S_smul_pow_four (z : ℍ) :
    theta3 (ModularGroup.S • z) ^ 4 = -(z : ℂ) ^ 2 * theta3 z ^ 4 := by
  unfold theta3
  rw [jacobiTheta_S_smul, mul_pow, cpow_half_pow_four_neg_I_mul]

/-- Inversion `θ₂(-1/z) = (-i z)^(1/2) θ₄(z)`. -/
theorem theta2_S_smul (z : ℍ) :
    theta2 (ModularGroup.S • z) = (-I * (z : ℂ)) ^ (1 / 2 : ℂ) * theta4 z := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) (z : ℂ)
  have h0 : (z : ℂ) ≠ 0 := z.ne_zero
  have h1 : (-I * (z : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h0)
  have hS : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, one_div]
  have harg : (1 / 2 : ℂ) / (z : ℂ) = -(((ModularGroup.S • z : ℍ) : ℂ) / 2) := by
    rw [hS]; field_simp
  have hexp : cexp (-π * I * (1 / 2 : ℂ) ^ 2 / (z : ℂ)) =
      cexp (π * I * ((ModularGroup.S • z : ℍ) : ℂ) / 4) := by
    rw [hS]; congr 1; field_simp; ring
  have hth4 : theta4 z = 1 / (-I * (z : ℂ)) ^ (1 / 2 : ℂ) * theta2 (ModularGroup.S • z) := by
    unfold theta4 theta2
    rw [hfe, hexp, harg, jacobiTheta₂_neg_left, ← hS, mul_assoc]
  rw [hth4, ← mul_assoc, mul_one_div_cancel h1, one_mul]

/-- Inversion `θ₂(-1/z)⁴ = -z² θ₄(z)⁴`. -/
theorem theta2_S_smul_pow_four (z : ℍ) :
    theta2 (ModularGroup.S • z) ^ 4 = -(z : ℂ) ^ 2 * theta4 z ^ 4 := by
  rw [theta2_S_smul, mul_pow, cpow_half_pow_four_neg_I_mul]

/-- Inversion `θ₄(-1/z)⁴ = -z² θ₂(z)⁴`. -/
theorem theta4_S_smul_pow_four (z : ℍ) :
    theta4 (ModularGroup.S • z) ^ 4 = -(z : ℂ) ^ 2 * theta2 z ^ 4 := by
  have h := theta2_S_smul_pow_four (ModularGroup.S • z)
  have hSS : ModularGroup.S • (ModularGroup.S • z) = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_S_smul]
    simp [inv_neg, neg_neg, inv_inv]
  have hS : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, one_div]
  rw [hSS, hS] at h
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  calc theta4 (ModularGroup.S • z) ^ 4
      = -(z : ℂ) ^ 2 * (-(-1 / (z : ℂ)) ^ 2 * theta4 (ModularGroup.S • z) ^ 4) := by
          field_simp
    _ = -(z : ℂ) ^ 2 * theta2 z ^ 4 := by rw [← h]

/-- Limit of `θ₃` at `i∞`. -/
theorem tendsto_theta3_atImInfty : Tendsto theta3 atImInfty (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp : Tendsto (fun z : ℍ => Real.exp (-π * z.im)) atImInfty (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)))).comp
      tendsto_comap
  have hbound : Tendsto (fun z : ℍ => 2 / (1 - Real.exp (-π * z.im)) * Real.exp (-π * z.im))
      atImInfty (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp) (by norm_num : (1 - 0 : ℝ) ≠ 0)).mul hexp
    simpa only [Pi.div_apply, sub_zero, div_one, mul_zero] using h1
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with z hz
  rw [Complex.dist_eq]
  exact lt_of_le_of_lt (norm_jacobiTheta_sub_one_le z.2) hz

/-- Limit of `θ₄` at `i∞`. -/
theorem tendsto_theta4_atImInfty : Tendsto theta4 atImInfty (𝓝 1) := by
  have hcomp : theta4 = fun z : ℍ => theta3 ((1 : ℝ) +ᵥ z) := by
    ext z; exact (theta3_vadd_one z).symm
  rw [hcomp]
  refine tendsto_theta3_atImInfty.comp ?_
  rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
  simpa [Function.comp_def, UpperHalfPlane.vadd_im] using tendsto_comap

/-- Norm bound for `θ₂(z)` on `ℍ`. -/
theorem norm_theta2_le (z : ℍ) :
    ‖theta2 z‖ ≤ 2 * Real.exp (-π * z.im / 4) / (1 - Real.exp (-π * z.im)) := by
  rw [theta2_eq_tsum]
  have hr_pos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have hr_lt : Real.exp (-π * z.im) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) z.im_pos)
  let g : ℤ → ℝ := fun n => ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ))‖
  have hterm : ∀ n : ℤ, g n = Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * z.im) := by
    intro n
    simp only [g, Complex.norm_exp]
    congr 1
    have h1 : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) =
        ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
    ring
  have hle : ∀ n : ℕ, g n ≤ Real.exp (-π * z.im / 4) * Real.exp (-π * z.im) ^ n := by
    intro n
    rw [hterm, Int.cast_natCast, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (1 / 4 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have hpi : 0 < π * z.im := mul_pos Real.pi_pos z.im_pos
    nlinarith
  have hsum_nat : Summable fun n : ℕ => Real.exp (-π * z.im / 4) * Real.exp (-π * z.im) ^ n :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have hsum_pos : Summable fun n : ℕ => g n :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_nat
  have hneg_eq : ∀ n : ℕ, g (-(n + 1 : ℕ)) = g n := by
    intro n
    rw [hterm, hterm]
    congr 1
    push_cast
    ring
  have hsum_int : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_pos, ?_⟩
    rw [← summable_nat_add_iff 1]
    exact hsum_pos.congr fun n => (hneg_eq n).symm
  have hsplit_int : ∑' n : ℤ, g n = 2 * ∑' n : ℕ, g n := by
    have h1 := hsum_int.hasSum.nat_add_neg
    have h2 : HasSum (fun n : ℕ => g (n + 1) + g (-(n + 1 : ℕ)))
        (∑' n : ℤ, g n + g 0 - (g 0 + g 0)) := by
      have h' := (hasSum_nat_add_iff' 1).mpr h1
      simpa [Finset.sum_range_one] using h'
    have h3 : HasSum (fun n : ℕ => g (n + 1)) (∑' n : ℕ, g n - g 0) := by
      have h' := (hasSum_nat_add_iff' 1).mpr hsum_pos.hasSum
      simpa [Finset.sum_range_one] using h'
    have h4 : HasSum (fun n : ℕ => g (-(n + 1 : ℕ))) (∑' n : ℕ, g n) :=
      hsum_pos.hasSum.congr_fun fun n => hneg_eq n
    have heq := (h3.add h4).unique h2
    linarith
  calc ‖∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ))‖
      ≤ ∑' n : ℤ, g n := norm_tsum_le_tsum_norm hsum_int
    _ = 2 * ∑' n : ℕ, g n := hsplit_int
    _ ≤ 2 * ∑' n : ℕ, Real.exp (-π * z.im / 4) * Real.exp (-π * z.im) ^ n := by
        exact mul_le_mul_of_nonneg_left (hsum_pos.tsum_le_tsum hle hsum_nat) (by norm_num)
    _ = 2 * Real.exp (-π * z.im / 4) / (1 - Real.exp (-π * z.im)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt]
        ring

/-- Limit of `θ₂` at `i∞`. -/
theorem tendsto_theta2_atImInfty : Tendsto theta2 atImInfty (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp1 : Tendsto (fun z : ℍ => Real.exp (-π * z.im)) atImInfty (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))).comp tendsto_comap
  have hexp4 : Tendsto (fun z : ℍ => Real.exp (-π * z.im / 4)) atImInfty (𝓝 0) := by
    have h4 : (fun z : ℍ => Real.exp (-π * z.im / 4)) =
        fun z : ℍ => Real.exp ((-π / 4) * z.im) := by
      ext z; congr 1; ring
    rw [h4]
    exact (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))).comp tendsto_comap
  have hbound : Tendsto (fun z : ℍ => 2 * Real.exp (-π * z.im / 4) / (1 - Real.exp (-π * z.im)))
      atImInfty (𝓝 0) := by
    have h1 := (hexp4.const_mul 2).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp1)
      (by norm_num : (1 - 0 : ℝ) ≠ 0)
    have h2 : (2 * 0) / (1 - 0 : ℝ) = 0 := by norm_num
    rw [h2] at h1
    exact h1.congr fun _ => rfl
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with z hz
  rw [Complex.dist_eq, sub_zero]
  exact lt_of_le_of_lt (norm_theta2_le z) hz

private lemma mkLevelOneForm_eq_smul {k : ℤ} {g : ModularForm 𝒮ℒ k}
    (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k) = 1)
    {f : ℍ → ℂ} (hS : f ∣[k] ModularGroup.S = f) (hT : f ∣[k] ModularGroup.T = f)
    (hholo : MDiff f) {l : ℂ} (hf : Tendsto f atImInfty (𝓝 l))
    (hg : Tendsto (g : ℍ → ℂ) atImInfty (𝓝 1)) :
    ∀ z : ℍ, f z = l * g z := by
  have hslash : ∀ γ : SL(2, ℤ), f ∣[k] γ = f := slash_action_generators_SL2Z hS hT
  let F : ModularForm 𝒮ℒ k := {
    toFun := f
    slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ hslash γ
    holo' := hholo
    bdd_at_cusps' := fun hc => (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ =>
      (hslash γ).symm ▸ hf.isBigO_one ℝ
  }
  have hg_ne : g ≠ 0 := fun h =>
    one_ne_zero (tendsto_nhds_unique (h ▸ hg) tendsto_const_nhds)
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_ne_zero' g hg_ne).mp (Module.rank_eq_one_iff_finrank_eq_one.mp hrank) F
  have hfg : ∀ z : ℍ, f z = c * g z := fun z => by
    have h := congrArg (fun (m : ModularForm 𝒮ℒ k) => m z) hc.symm
    exact h
  have hcl : c = l := by
    have hlim : Tendsto f atImInfty (𝓝 (c * 1)) := by
      have := hg.const_mul c
      exact this.congr fun z => (hfg z).symm
    simpa using tendsto_nhds_unique hlim hf
  intro z
  rw [hfg z, hcl]

private lemma denom_T_eq_one (w : ℍ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T)) w = 1 := by
  simp [UpperHalfPlane.denom, ModularGroup.T]

/-- **Jacobi's abstruse identity**: `θ₃(z)⁴ = θ₂(z)⁴ + θ₄(z)⁴` for all `z ∈ ℍ`. -/
theorem jacobi_abstruse_identity (z : ℍ) :
    theta3 z ^ 4 = theta2 z ^ 4 + theta4 z ^ 4 := by
  let J : ℍ → ℂ := fun w => theta3 w ^ 4 - theta2 w ^ 4 - theta4 w ^ 4
  let f : ℍ → ℂ := fun w => J w ^ 2
  have hS : f ∣[(4 : ℤ)] ModularGroup.S = f := by
    ext w
    rw [SL_slash_apply]
    simp only [f, J, ModularGroup.denom_S, theta3_S_smul_pow_four,
      theta2_S_smul_pow_four, theta4_S_smul_pow_four]
    have hw : (w : ℂ) ≠ 0 := w.ne_zero
    field_simp
    ring
  have hT : f ∣[(4 : ℤ)] ModularGroup.T = f := by
    ext w
    rw [SL_slash_apply, modular_T_smul, denom_T_eq_one]
    simp only [f, J, one_zpow, mul_one,
      theta3_vadd_one, theta4_vadd_one, theta2_pow_four_vadd_one]
    ring
  have hholo : MDiff f :=
    (((theta3_mdifferentiable.pow 4).sub (theta2_mdifferentiable.pow 4)).sub
      (theta4_mdifferentiable.pow 4)).pow 2
  have hlim : Tendsto f atImInfty (𝓝 0) := by
    have := (((tendsto_theta3_atImInfty.pow 4).sub (tendsto_theta2_atImInfty.pow 4)).sub
      (tendsto_theta4_atImInfty.pow 4)).pow 2
    simpa [f, J] using this
  have h0 := mkLevelOneForm_eq_smul (g := E₄) levelOne_weight_four_rank_one
    hS hT hholo hlim tendsto_E_atImInfty z
  simp only [f, J, zero_mul, sq_eq_zero_iff] at h0
  linear_combination h0

/-- Expression for `E₄` in terms of Jacobi theta constants:
`E₄(z) = (θ₂(z)⁸ + θ₃(z)⁸ + θ₄(z)⁸) / 2`. -/
theorem E₄_eq_theta (z : ℍ) :
    E₄ z = (theta2 z ^ 8 + theta3 z ^ 8 + theta4 z ^ 8) / 2 := by
  let f : ℍ → ℂ := fun w => (theta2 w ^ 8 + theta3 w ^ 8 + theta4 w ^ 8) / 2
  have hS : f ∣[(4 : ℤ)] ModularGroup.S = f := by
    ext w
    rw [SL_slash_apply]
    simp only [f, ModularGroup.denom_S]
    have h2 : theta2 (ModularGroup.S • w) ^ 8 = (w : ℂ) ^ 4 * theta4 w ^ 8 := by
      calc theta2 (ModularGroup.S • w) ^ 8 = (theta2 (ModularGroup.S • w) ^ 4) ^ 2 := by ring
        _ = (-(w : ℂ) ^ 2 * theta4 w ^ 4) ^ 2 := by rw [theta2_S_smul_pow_four]
        _ = (w : ℂ) ^ 4 * theta4 w ^ 8 := by ring
    have h3 : theta3 (ModularGroup.S • w) ^ 8 = (w : ℂ) ^ 4 * theta3 w ^ 8 := by
      calc theta3 (ModularGroup.S • w) ^ 8 = (theta3 (ModularGroup.S • w) ^ 4) ^ 2 := by ring
        _ = (-(w : ℂ) ^ 2 * theta3 w ^ 4) ^ 2 := by rw [theta3_S_smul_pow_four]
        _ = (w : ℂ) ^ 4 * theta3 w ^ 8 := by ring
    have h4 : theta4 (ModularGroup.S • w) ^ 8 = (w : ℂ) ^ 4 * theta2 w ^ 8 := by
      calc theta4 (ModularGroup.S • w) ^ 8 = (theta4 (ModularGroup.S • w) ^ 4) ^ 2 := by ring
        _ = (-(w : ℂ) ^ 2 * theta2 w ^ 4) ^ 2 := by rw [theta4_S_smul_pow_four]
        _ = (w : ℂ) ^ 4 * theta2 w ^ 8 := by ring
    rw [h2, h3, h4]
    have hw : (w : ℂ) ≠ 0 := w.ne_zero
    field_simp
    ring
  have hT : f ∣[(4 : ℤ)] ModularGroup.T = f := by
    ext w
    rw [SL_slash_apply, modular_T_smul, denom_T_eq_one]
    simp only [f, one_zpow, mul_one, theta3_vadd_one, theta4_vadd_one]
    have h2 : theta2 ((1 : ℝ) +ᵥ w) ^ 8 = theta2 w ^ 8 := by
      calc theta2 ((1 : ℝ) +ᵥ w) ^ 8 = (theta2 ((1 : ℝ) +ᵥ w) ^ 4) ^ 2 := by ring
        _ = (-(theta2 w ^ 4)) ^ 2 := by rw [theta2_pow_four_vadd_one]
        _ = theta2 w ^ 8 := by ring
    rw [h2]
    ring
  have hholo : MDiff f :=
    (((theta2_mdifferentiable.pow 8).add (theta3_mdifferentiable.pow 8)).add
      (theta4_mdifferentiable.pow 8)).div mdifferentiable_const (fun _ => two_ne_zero)
  have hlim : Tendsto f atImInfty (𝓝 1) := by
    have := (((tendsto_theta2_atImInfty.pow 8).add (tendsto_theta3_atImInfty.pow 8)).add
      (tendsto_theta4_atImInfty.pow 8)).div_const 2
    simpa [f] using this
  have h := mkLevelOneForm_eq_smul (g := E₄) levelOne_weight_four_rank_one
    hS hT hholo hlim tendsto_E_atImInfty z
  simpa [f] using h.symm

/-- Expression for `E₆` in terms of Jacobi theta constants. -/
theorem E₆_eq_theta (z : ℍ) :
    E₆ z = (theta3 z ^ 4 + theta4 z ^ 4) * (theta3 z ^ 4 + theta2 z ^ 4) *
      (theta4 z ^ 4 - theta2 z ^ 4) / 2 := by
  let f : ℍ → ℂ := fun w =>
    (theta3 w ^ 4 + theta4 w ^ 4) * (theta3 w ^ 4 + theta2 w ^ 4) *
      (theta4 w ^ 4 - theta2 w ^ 4) / 2
  have hS : f ∣[(6 : ℤ)] ModularGroup.S = f := by
    ext w
    rw [SL_slash_apply]
    simp only [f, ModularGroup.denom_S, theta3_S_smul_pow_four,
      theta2_S_smul_pow_four, theta4_S_smul_pow_four]
    have hw : (w : ℂ) ≠ 0 := w.ne_zero
    field_simp
    ring
  have hT : f ∣[(6 : ℤ)] ModularGroup.T = f := by
    ext w
    rw [SL_slash_apply, modular_T_smul, denom_T_eq_one]
    simp only [f, one_zpow, mul_one,
      theta3_vadd_one, theta4_vadd_one, theta2_pow_four_vadd_one]
    ring
  have hholo : MDiff f :=
    ((((theta3_mdifferentiable.pow 4).add (theta4_mdifferentiable.pow 4)).mul
      ((theta3_mdifferentiable.pow 4).add (theta2_mdifferentiable.pow 4))).mul
      ((theta4_mdifferentiable.pow 4).sub (theta2_mdifferentiable.pow 4))).div
      mdifferentiable_const (fun _ => two_ne_zero)
  have hlim : Tendsto f atImInfty (𝓝 1) := by
    have := ((((tendsto_theta3_atImInfty.pow 4).add (tendsto_theta4_atImInfty.pow 4)).mul
      ((tendsto_theta3_atImInfty.pow 4).add (tendsto_theta2_atImInfty.pow 4))).mul
      ((tendsto_theta4_atImInfty.pow 4).sub (tendsto_theta2_atImInfty.pow 4))).div_const 2
    simpa [f] using this
  have h := mkLevelOneForm_eq_smul (g := E₆) levelOne_weight_six_rank_one
    hS hT hholo hlim tendsto_E_atImInfty z
  simpa [f] using h.symm

/-- Expression for the modular discriminant `Δ(z) = (θ₂(z) θ₃(z) θ₄(z))⁸ / 256`. -/
theorem discriminant_eq_theta (z : ℍ) :
    ModularForm.discriminant z = (theta2 z * theta3 z * theta4 z) ^ 8 / 256 := by
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, E₄_eq_theta, E₆_eq_theta]
  have hj := jacobi_abstruse_identity z
  have h28 : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have h38 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  have h48 : theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 := by ring
  have hprod : (theta2 z * theta3 z * theta4 z) ^ 8 =
      (theta2 z ^ 4) ^ 2 * (theta3 z ^ 4) ^ 2 * (theta4 z ^ 4) ^ 2 := by ring
  rw [h28, h38, h48, hprod, hj]
  ring

/-- `θ₂(z) ≠ 0` for all `z ∈ ℍ`. -/
theorem theta2_ne_zero (z : ℍ) : theta2 z ≠ 0 := by
  intro h
  have hΔ := ModularForm.discriminant_ne_zero z
  rw [discriminant_eq_theta, h] at hΔ
  simp at hΔ

/-- `θ₃(z) ≠ 0` for all `z ∈ ℍ`. -/
theorem theta3_ne_zero (z : ℍ) : theta3 z ≠ 0 := by
  intro h
  have hΔ := ModularForm.discriminant_ne_zero z
  rw [discriminant_eq_theta, h] at hΔ
  simp at hΔ

/-- `θ₄(z) ≠ 0` for all `z ∈ ℍ`. -/
theorem theta4_ne_zero (z : ℍ) : theta4 z ≠ 0 := by
  intro h
  have hΔ := ModularForm.discriminant_ne_zero z
  rw [discriminant_eq_theta, h] at hΔ
  simp at hΔ

/-! ### Section 2: Viazovska's modular kernels `φ₀`, `φ₋₂`, `φ₋₄` and `ψ₀`, `ψ_I`, `ψ_S`, `ψ_T` -/

/-- Viazovska's quasimodular weight-0 kernel `φ₀(z) = (E₂(z) E₄(z) - E₆(z))² / Δ(z)`. -/
def phi0 (z : ℍ) : ℂ :=
  (E2 z * E₄ z - E₆ z) ^ 2 / ModularForm.discriminant z

/-- Auxiliary weight-(-2) quasimodular form `φ₋₂(z) = E₄(z) (E₂(z) E₄(z) - E₆(z)) / Δ(z)`. -/
def phiM2 (z : ℍ) : ℂ :=
  E₄ z * (E2 z * E₄ z - E₆ z) / ModularForm.discriminant z

/-- Auxiliary weight-(-4) modular form `φ₋₄(z) = E₄(z)² / Δ(z)`. -/
def phiM4 (z : ℍ) : ℂ :=
  E₄ z ^ 2 / ModularForm.discriminant z

/-- Primitive weight-(-2) theta kernel `ψ₀(z) = 128 (θ₃(z)⁴ + θ₄(z)⁴) / θ₂(z)⁸`. -/
def psi0 (z : ℍ) : ℂ :=
  128 * (theta3 z ^ 4 + theta4 z ^ 4) / theta2 z ^ 8

/-- Viazovska's weight-(-2) kernel `ψ_I` (decaying at `i∞`), equal to
`128 ((θ₃⁴ + θ₂⁴) / θ₄⁸ + (θ₂⁴ - θ₄⁴) / θ₃⁸)`. -/
def psiI (z : ℍ) : ℂ :=
  128 * theta2 z ^ 4 *
    (2 * theta2 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4 + 5 * theta4 z ^ 8) /
    (theta3 z ^ 8 * theta4 z ^ 8)

/-- Viazovska's weight-(-2) kernel `ψ_S = -ψ_I |[-2] S` (decaying super-exponentially at `0`). -/
def psiS (z : ℍ) : ℂ :=
  128 * theta4 z ^ 4 *
    (2 * theta4 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4 + 5 * theta2 z ^ 8) /
    (theta2 z ^ 8 * theta3 z ^ 8)

/-- Viazovska's weight-(-2) kernel `ψ_T = ψ_S(· + 1)` satisfying `ψ_T |[-2] S = -ψ_T`. -/
def psiT (z : ℍ) : ℂ :=
  128 * theta3 z ^ 4 *
    (2 * theta2 z ^ 8 - theta2 z ^ 4 * theta4 z ^ 4 + 2 * theta4 z ^ 8) /
    (theta2 z ^ 8 * theta4 z ^ 8)

/-- Pointwise `T`-invariance of `E₂`. -/
theorem E2_vadd_one (z : ℍ) : E2 ((1 : ℝ) +ᵥ z) = E2 z := by
  have h := congrFun (E2_slash_action ModularGroup.T) z
  rw [SL_slash_apply, modular_T_smul, denom_T_eq_one, D2_T] at h
  simpa using h

/-- Pointwise `S`-transformation of `E₂`: `E₂(-1/z) = z² E₂(z) - (6i / π) z`. -/
theorem E2_S_smul (z : ℍ) :
    E2 (ModularGroup.S • z) = (z : ℂ) ^ 2 * E2 z - (6 * I / π) * (z : ℂ) := by
  have h := congrFun (E2_slash_action ModularGroup.S) z
  rw [SL_slash_apply, ModularGroup.denom_S] at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2_S, riemannZeta_two] at h
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h' : E2 (ModularGroup.S • z) * ((z : ℂ) ^ 2)⁻¹ =
      E2 z - 1 / (2 * ((π : ℂ) ^ 2 / 6)) * (2 * π * I / (z : ℂ)) := by
    simpa [zpow_neg, zpow_ofNat] using h
  have hmul := congrArg (fun w => w * (z : ℂ) ^ 2) h'
  simp only [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hz), mul_one] at hmul
  rw [hmul]
  field_simp

/-- Pointwise `T`-invariance of `E₄`. -/
theorem E₄_vadd_one (z : ℍ) : E₄ ((1 : ℝ) +ᵥ z) = E₄ z := by
  have h := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₄ z one_mem_strictPeriods_SL
  exact h

/-- Pointwise `S`-transformation of `E₄`: `E₄(-1/z) = z⁴ E₄(z)`. -/
theorem E₄_S_smul (z : ℍ) : E₄ (ModularGroup.S • z) = (z : ℂ) ^ 4 * E₄ z := by
  have h := congrFun (SlashInvariantForm.slash_action_eqn E₄ _
    (MonoidHom.mem_range.mpr ⟨ModularGroup.S, rfl⟩)) z
  change (⇑E₄ ∣[(4 : ℤ)] ModularGroup.S) z = E₄ z at h
  rw [SL_slash_apply, ModularGroup.denom_S] at h
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hmul := congrArg (fun w => w * (z : ℂ) ^ 4) h
  simp only [zpow_neg, zpow_ofNat, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hz), mul_one] at hmul
  rw [hmul, mul_comm]

/-- Pointwise `T`-invariance of `E₆`. -/
theorem E₆_vadd_one (z : ℍ) : E₆ ((1 : ℝ) +ᵥ z) = E₆ z :=
  SlashInvariantForm.vAdd_apply_of_mem_strictPeriods E₆ z one_mem_strictPeriods_SL

/-- Pointwise `S`-transformation of `E₆`: `E₆(-1/z) = z⁶ E₆(z)`. -/
theorem E₆_S_smul (z : ℍ) : E₆ (ModularGroup.S • z) = (z : ℂ) ^ 6 * E₆ z := by
  have h := congrFun (SlashInvariantForm.slash_action_eqn E₆ _
    (MonoidHom.mem_range.mpr ⟨ModularGroup.S, rfl⟩)) z
  change (⇑E₆ ∣[(6 : ℤ)] ModularGroup.S) z = E₆ z at h
  rw [SL_slash_apply, ModularGroup.denom_S] at h
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hmul := congrArg (fun w => w * (z : ℂ) ^ 6) h
  simp only [zpow_neg, zpow_ofNat, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hz), mul_one] at hmul
  rw [hmul, mul_comm]

/-- Pointwise `T`-invariance of `Δ`. -/
theorem discriminant_vadd_one (z : ℍ) :
    ModularForm.discriminant ((1 : ℝ) +ᵥ z) = ModularForm.discriminant z := by
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq,
    E₄_vadd_one, E₆_vadd_one]

/-- Pointwise `S`-transformation of `Δ`: `Δ(-1/z) = z¹² Δ(z)`. -/
theorem discriminant_S_smul (z : ℍ) :
    ModularForm.discriminant (ModularGroup.S • z) = (z : ℂ) ^ 12 * ModularForm.discriminant z := by
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq,
    E₄_S_smul, E₆_S_smul]
  ring

/-- `1`-periodicity of `φ₀`. -/
theorem phi0_vadd_one (z : ℍ) : phi0 ((1 : ℝ) +ᵥ z) = phi0 z := by
  simp only [phi0, E2_vadd_one, E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one]

/-- `1`-periodicity of `φ₋₂`. -/
theorem phiM2_vadd_one (z : ℍ) : phiM2 ((1 : ℝ) +ᵥ z) = phiM2 z := by
  simp only [phiM2, E2_vadd_one, E₄_vadd_one, E₆_vadd_one, discriminant_vadd_one]

/-- `1`-periodicity of `φ₋₄`. -/
theorem phiM4_vadd_one (z : ℍ) : phiM4 ((1 : ℝ) +ᵥ z) = phiM4 z := by
  simp only [phiM4, E₄_vadd_one, discriminant_vadd_one]

/-- `(-1)`-periodicity of `φ₀`, `φ₋₂`, `φ₋₄`. -/
theorem phi0_vadd_neg_one (z : ℍ) : phi0 ((-1 : ℝ) +ᵥ z) = phi0 z := by
  have h := phi0_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- `(-1)`-periodicity of `φ₋₂`. -/
theorem phiM2_vadd_neg_one (z : ℍ) : phiM2 ((-1 : ℝ) +ᵥ z) = phiM2 z := by
  have h := phiM2_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- `(-1)`-periodicity of `φ₋₄`. -/
theorem phiM4_vadd_neg_one (z : ℍ) : phiM4 ((-1 : ℝ) +ᵥ z) = phiM4 z := by
  have h := phiM4_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- Quasimodular inversion identity for `φ₀`:
`z² φ₀(-1/z) = z² φ₀(z) - (12i / π) z φ₋₂(z) - (36 / π²) φ₋₄(z)`. -/
theorem z_sq_mul_phi0_S_smul (z : ℍ) :
    (z : ℂ) ^ 2 * phi0 (ModularGroup.S • z) =
      (z : ℂ) ^ 2 * phi0 z - (12 * I / π) * (z : ℂ) * phiM2 z -
        (36 / (π : ℂ) ^ 2) * phiM4 z := by
  simp only [phi0, phiM2, phiM4, E2_S_smul, E₄_S_smul, E₆_S_smul, discriminant_S_smul]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hΔ : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Key second-difference cancellation identity for the `+1`-eigenfunction kernel:
`(z + 1)² φ₀(-1/(z+1)) + (z - 1)² φ₀(-1/(z-1)) - 2 z² φ₀(-1/z) = 2 φ₀(z)`. -/
theorem phi0_S_second_diff (z : ℍ) :
    ((z : ℂ) + 1) ^ 2 * phi0 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) +
      ((z : ℂ) - 1) ^ 2 * phi0 (ModularGroup.S • ((-1 : ℝ) +ᵥ z)) -
      2 * (z : ℂ) ^ 2 * phi0 (ModularGroup.S • z) = 2 * phi0 z := by
  have h1 := z_sq_mul_phi0_S_smul ((1 : ℝ) +ᵥ z)
  have h2 := z_sq_mul_phi0_S_smul ((-1 : ℝ) +ᵥ z)
  have h0 := z_sq_mul_phi0_S_smul z
  have hv1 : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    simp [UpperHalfPlane.coe_vadd, add_comm]
  have hv2 : (((-1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) - 1 := by
    simp [UpperHalfPlane.coe_vadd, sub_eq_add_neg, add_comm]
  rw [hv1, phi0_vadd_one, phiM2_vadd_one, phiM4_vadd_one] at h1
  rw [hv2, phi0_vadd_neg_one, phiM2_vadd_neg_one, phiM4_vadd_neg_one] at h2
  rw [h1, h2, mul_assoc (2 : ℂ), h0]
  ring

/-- Decomposition of `ψ_I` into two elementary theta quotients. -/
theorem psiI_eq_decomp (z : ℍ) :
    psiI z = 128 * ((theta3 z ^ 4 + theta2 z ^ 4) / theta4 z ^ 8 +
      (theta2 z ^ 4 - theta4 z ^ 4) / theta3 z ^ 8) := by
  unfold psiI
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  have hj := jacobi_abstruse_identity z
  have h38 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  field_simp
  rw [h38, hj]
  ring

/-- Decomposition of `ψ_S` in terms of `ψ₀`. -/
theorem psiS_eq_decomp (z : ℍ) :
    psiS z = psi0 z + 128 * (theta4 z ^ 4 - theta2 z ^ 4) / theta3 z ^ 8 := by
  unfold psiS psi0
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have hj := jacobi_abstruse_identity z
  have h38 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  field_simp
  rw [h38, hj]
  ring

/-- Decomposition of `ψ_T` in terms of `ψ₀`. -/
theorem psiT_eq_decomp (z : ℍ) :
    psiT z = psi0 z + 128 * (theta3 z ^ 4 + theta2 z ^ 4) / theta4 z ^ 8 := by
  unfold psiT psi0
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  have hj := jacobi_abstruse_identity z
  have h48 : theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 := by ring
  have h28 : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  field_simp
  rw [h48, h28, hj]
  ring

/-- Fundamental linear relation `ψ_T(z) - ψ_S(z) = ψ_I(z)`. -/
theorem psiT_sub_psiS (z : ℍ) : psiT z - psiS z = psiI z := by
  rw [psiT_eq_decomp, psiS_eq_decomp, psiI_eq_decomp]
  ring

/-- `1`-periodicity of `ψ₀`. -/
theorem psi0_vadd_one (z : ℍ) : psi0 ((1 : ℝ) +ᵥ z) = psi0 z := by
  unfold psi0
  have h28 : theta2 ((1 : ℝ) +ᵥ z) ^ 8 = theta2 z ^ 8 := by
    calc theta2 ((1 : ℝ) +ᵥ z) ^ 8 = (theta2 ((1 : ℝ) +ᵥ z) ^ 4) ^ 2 := by ring
      _ = (-(theta2 z ^ 4)) ^ 2 := by rw [theta2_pow_four_vadd_one]
      _ = theta2 z ^ 8 := by ring
  rw [theta3_vadd_one, theta4_vadd_one, h28, add_comm]

/-- Translation `ψ_S(z + 1) = ψ_T(z)`. -/
theorem psiS_vadd_one (z : ℍ) : psiS ((1 : ℝ) +ᵥ z) = psiT z := by
  rw [psiS_eq_decomp, psiT_eq_decomp, psi0_vadd_one, theta3_vadd_one, theta4_vadd_one,
    theta2_pow_four_vadd_one]
  ring

/-- Translation `ψ_T(z + 1) = ψ_S(z)`. -/
theorem psiT_vadd_one (z : ℍ) : psiT ((1 : ℝ) +ᵥ z) = psiS z := by
  rw [psiT_eq_decomp, psiS_eq_decomp, psi0_vadd_one, theta3_vadd_one, theta4_vadd_one,
    theta2_pow_four_vadd_one]
  ring

/-- Translation `ψ_T(z - 1) = ψ_S(z)`. -/
theorem psiT_vadd_neg_one (z : ℍ) : psiT ((-1 : ℝ) +ᵥ z) = psiS z := by
  have h := psiS_vadd_one ((-1 : ℝ) +ᵥ z)
  rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
  exact h.symm

/-- Translation `ψ_I(z + 1) = -ψ_I(z)`. -/
theorem psiI_vadd_one (z : ℍ) : psiI ((1 : ℝ) +ᵥ z) = -psiI z := by
  rw [← psiT_sub_psiS, psiT_vadd_one, psiS_vadd_one, ← psiT_sub_psiS]
  ring

/-- Weight-`(-2)` anti-invariance `z² ψ_T(-1/z) = -ψ_T(z)`. -/
theorem z_sq_mul_psiT_S_smul (z : ℍ) :
    (z : ℂ) ^ 2 * psiT (ModularGroup.S • z) = -psiT z := by
  unfold psiT
  have h28 : theta2 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta4 z ^ 8 := by
    calc theta2 (ModularGroup.S • z) ^ 8 = (theta2 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta4 z ^ 4) ^ 2 := by rw [theta2_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta4 z ^ 8 := by ring
  have h48 : theta4 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta2 z ^ 8 := by
    calc theta4 (ModularGroup.S • z) ^ 8 = (theta4 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta2 z ^ 4) ^ 2 := by rw [theta4_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta2 z ^ 8 := by ring
  rw [theta3_S_smul_pow_four, theta2_S_smul_pow_four, theta4_S_smul_pow_four, h28, h48]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  field_simp
  ring

/-- Weight-`(-2)` inversion `z² ψ_S(-1/z) = -ψ_I(z)`. -/
theorem z_sq_mul_psiS_S_smul (z : ℍ) :
    (z : ℂ) ^ 2 * psiS (ModularGroup.S • z) = -psiI z := by
  unfold psiS psiI
  have h28 : theta2 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta4 z ^ 8 := by
    calc theta2 (ModularGroup.S • z) ^ 8 = (theta2 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta4 z ^ 4) ^ 2 := by rw [theta2_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta4 z ^ 8 := by ring
  have h38 : theta3 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta3 z ^ 8 := by
    calc theta3 (ModularGroup.S • z) ^ 8 = (theta3 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta3 z ^ 4) ^ 2 := by rw [theta3_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta3 z ^ 8 := by ring
  have h48 : theta4 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta2 z ^ 8 := by
    calc theta4 (ModularGroup.S • z) ^ 8 = (theta4 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta2 z ^ 4) ^ 2 := by rw [theta4_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta2 z ^ 8 := by ring
  rw [theta2_S_smul_pow_four, theta4_S_smul_pow_four, h28, h38, h48]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  field_simp

/-- Weight-`(-2)` inversion `z² ψ_I(-1/z) = -ψ_S(z)`. -/
theorem z_sq_mul_psiI_S_smul (z : ℍ) :
    (z : ℂ) ^ 2 * psiI (ModularGroup.S • z) = -psiS z := by
  rw [← psiT_sub_psiS, mul_sub, z_sq_mul_psiT_S_smul, z_sq_mul_psiS_S_smul, ← psiT_sub_psiS]
  ring

/-- Key cancellation identity `Δ(z) (ψ_S(z) - φ₋₄(z))` with no `q⁻¹` pole at `i∞`. -/
theorem discriminant_mul_psiS_sub_phiM4 (z : ℍ) :
    ModularForm.discriminant z * (psiS z - phiM4 z) =
      theta4 z ^ 16 * ((theta3 z ^ 4 + theta4 z ^ 4) / 2 - 1) +
        2 * theta2 z ^ 4 * theta4 z ^ 12 * (theta4 z ^ 4 - 1) +
        theta2 z ^ 8 * theta4 z ^ 8 * (5 / 2 * theta4 z ^ 4 - 3) -
        2 * theta2 z ^ 12 * theta4 z ^ 4 - theta2 z ^ 16 := by
  unfold psiS phiM4
  have hΔ : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  rw [mul_sub, mul_div_cancel₀ _ hΔ, discriminant_eq_theta, E₄_eq_theta]
  have hj := jacobi_abstruse_identity z
  have hprod : (theta2 z * theta3 z * theta4 z) ^ 8 =
      theta2 z ^ 8 * theta3 z ^ 8 * theta4 z ^ 8 := by ring
  have h38 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  rw [hprod]
  field_simp
  rw [h38, hj]
  ring

/-! #### Reflection symmetry `z ↦ -conj z` and reality on the imaginary axis -/

/-- Reflection `z ↦ -conj z` across the imaginary axis on `ℍ`. -/
def negConj (z : ℍ) : ℍ :=
  ⟨-(starRingEnd ℂ (z : ℂ)), by simpa using z.im_pos⟩

@[simp]
lemma coe_negConj (z : ℍ) : (negConj z : ℂ) = -(starRingEnd ℂ (z : ℂ)) := rfl

lemma theta3_negConj (z : ℍ) : theta3 (negConj z) = starRingEnd ℂ (theta3 z) := by
  unfold theta3
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta_eq_jacobiTheta₂, coe_negConj]
  simpa using (jacobiTheta₂_conj 0 (z : ℂ)).symm

lemma theta4_negConj (z : ℍ) : theta4 (negConj z) = starRingEnd ℂ (theta4 z) := by
  unfold theta4
  rw [coe_negConj]
  have h := (jacobiTheta₂_conj (1 / 2 : ℂ) (z : ℂ)).symm
  simpa [map_ofNat] using h

lemma theta2_negConj (z : ℍ) : theta2 (negConj z) = starRingEnd ℂ (theta2 z) := by
  unfold theta2
  rw [coe_negConj, map_mul, ← Complex.exp_conj]
  congr 1
  · congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  · have h := (jacobiTheta₂_conj ((z : ℂ) / 2) (z : ℂ)).symm
    rw [map_div₀, map_ofNat] at h
    have hneg := jacobiTheta₂_neg_left (-(starRingEnd ℂ (z : ℂ)) / 2) (-(starRingEnd ℂ (z : ℂ)))
    rw [← hneg]
    convert h using 2
    ring

lemma E2_negConj (z : ℍ) : E2 (negConj z) = starRingEnd ℂ (E2 z) := by
  rw [E2_eq_tsum_cexp, E2_eq_tsum_cexp, map_sub, map_one, map_mul, map_ofNat, Complex.conj_tsum]
  congr 2
  refine tsum_congr fun n => ?_
  rw [map_mul, map_pow, Complex.conj_natCast]
  congr 2
  simp only [coe_negConj, ← Complex.exp_conj,
    map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

lemma E₄_negConj (z : ℍ) : E₄ (negConj z) = starRingEnd ℂ (E₄ z) := by
  rw [E₄_eq_theta, E₄_eq_theta, theta2_negConj, theta3_negConj, theta4_negConj]
  simp [map_div₀, map_add, map_pow, map_ofNat]

lemma E₆_negConj (z : ℍ) : E₆ (negConj z) = starRingEnd ℂ (E₆ z) := by
  rw [E₆_eq_theta, E₆_eq_theta, theta2_negConj, theta3_negConj, theta4_negConj]
  simp [map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat]

lemma discriminant_negConj (z : ℍ) :
    ModularForm.discriminant (negConj z) = starRingEnd ℂ (ModularForm.discriminant z) := by
  rw [discriminant_eq_theta, discriminant_eq_theta, theta2_negConj, theta3_negConj, theta4_negConj]
  simp [map_div₀, map_mul, map_pow, map_ofNat]

lemma phi0_negConj (z : ℍ) : phi0 (negConj z) = starRingEnd ℂ (phi0 z) := by
  simp only [phi0, E2_negConj, E₄_negConj, E₆_negConj, discriminant_negConj,
    map_div₀, map_pow, map_sub, map_mul]

lemma psiI_negConj (z : ℍ) : psiI (negConj z) = starRingEnd ℂ (psiI z) := by
  simp only [psiI, theta2_negConj, theta3_negConj, theta4_negConj,
    map_div₀, map_mul, map_add, map_pow, map_ofNat]

lemma psiS_negConj (z : ℍ) : psiS (negConj z) = starRingEnd ℂ (psiS z) := by
  simp only [psiS, theta2_negConj, theta3_negConj, theta4_negConj,
    map_div₀, map_mul, map_add, map_pow, map_ofNat]

lemma psiT_negConj (z : ℍ) : psiT (negConj z) = starRingEnd ℂ (psiT z) := by
  simp only [psiT, theta2_negConj, theta3_negConj, theta4_negConj,
    map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat]

/-- Purely imaginary point `i t ∈ ℍ` for `t > 0`. -/
def imPt (t : ℝ) (ht : 0 < t) : ℍ :=
  ⟨I * t, by simpa using ht⟩

@[simp]
lemma coe_imPt (t : ℝ) (ht : 0 < t) : (imPt t ht : ℂ) = I * t := rfl

@[simp]
lemma imPt_im (t : ℝ) (ht : 0 < t) : (imPt t ht).im = t := by
  simp [imPt]

lemma negConj_imPt (t : ℝ) (ht : 0 < t) : negConj (imPt t ht) = imPt t ht := by
  apply UpperHalfPlane.ext
  simp [negConj, imPt]

lemma im_eq_zero_of_negConj_eq {f : ℍ → ℂ} (hf : ∀ z, f (negConj z) = starRingEnd ℂ (f z))
    (t : ℝ) (ht : 0 < t) : (f (imPt t ht)).im = 0 := by
  have h := hf (imPt t ht)
  rw [negConj_imPt] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-! #### Holomorphy of the modular kernels on `upperHalfPlaneSet` -/

private lemma differentiableOn_ofComplex_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) :
    DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) upperHalfPlaneSet :=
  UpperHalfPlane.mdifferentiable_iff.mp hf

private lemma phi0_mdifferentiable : MDiff phi0 :=
  (((E2_mdifferentiable.mul E₄.holo').sub E₆.holo').pow 2).div
    CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private lemma phiM2_mdifferentiable : MDiff phiM2 :=
  (E₄.holo'.mul ((E2_mdifferentiable.mul E₄.holo').sub E₆.holo')).div
    CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private lemma phiM4_mdifferentiable : MDiff phiM4 :=
  (E₄.holo'.pow 2).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero

private lemma psiI_mdifferentiable : MDiff psiI :=
  ((mdifferentiable_const.mul (theta2_mdifferentiable.pow 4)).mul
    (((mdifferentiable_const.mul (theta2_mdifferentiable.pow 8)).add
      ((mdifferentiable_const.mul (theta2_mdifferentiable.pow 4)).mul
        (theta4_mdifferentiable.pow 4))).add
      (mdifferentiable_const.mul (theta4_mdifferentiable.pow 8)))).div
    ((theta3_mdifferentiable.pow 8).mul (theta4_mdifferentiable.pow 8))
    (fun z => mul_ne_zero (pow_ne_zero 8 (theta3_ne_zero z)) (pow_ne_zero 8 (theta4_ne_zero z)))

private lemma psiS_mdifferentiable : MDiff psiS :=
  ((mdifferentiable_const.mul (theta4_mdifferentiable.pow 4)).mul
    (((mdifferentiable_const.mul (theta4_mdifferentiable.pow 8)).add
      ((mdifferentiable_const.mul (theta2_mdifferentiable.pow 4)).mul
        (theta4_mdifferentiable.pow 4))).add
      (mdifferentiable_const.mul (theta2_mdifferentiable.pow 8)))).div
    ((theta2_mdifferentiable.pow 8).mul (theta3_mdifferentiable.pow 8))
    (fun z => mul_ne_zero (pow_ne_zero 8 (theta2_ne_zero z)) (pow_ne_zero 8 (theta3_ne_zero z)))

private lemma psiT_mdifferentiable : MDiff psiT :=
  ((mdifferentiable_const.mul (theta3_mdifferentiable.pow 4)).mul
    (((mdifferentiable_const.mul (theta2_mdifferentiable.pow 8)).sub
      ((theta2_mdifferentiable.pow 4).mul (theta4_mdifferentiable.pow 4))).add
      (mdifferentiable_const.mul (theta4_mdifferentiable.pow 8)))).div
    ((theta2_mdifferentiable.pow 8).mul (theta4_mdifferentiable.pow 8))
    (fun z => mul_ne_zero (pow_ne_zero 8 (theta2_ne_zero z)) (pow_ne_zero 8 (theta4_ne_zero z)))

/-! #### Uniform asymptotic bounds for `Im z ≥ 1 / 2` -/

private lemma exp_neg_pi_div_two_lt : Real.exp (-π / 2) < 1 / 4 := by
  have hpi : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hsum := Real.sum_le_exp_of_nonneg (x := π / 2) (by positivity) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have hgt : (4 : ℝ) < Real.exp (π / 2) := by
    have h1 : (4 : ℝ) < 1 + π / 2 + (π / 2) ^ 2 / 2 + (π / 2) ^ 3 / 6 := by nlinarith
    norm_num at hsum
    linarith
  rw [show -π / 2 = -(π / 2) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by positivity) (by norm_num; linarith)

private lemma exp_neg_pi_lt : Real.exp (-π) < 4324 / 100000 := by
  have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have he1 : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (20085 / 1000 : ℝ) < Real.exp 3 := by
    have hpow : (271828 / 100000 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hsum := Real.sum_le_exp_of_nonneg (x := π - 3) (by linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have htail : (11515 / 10000 : ℝ) < Real.exp (π - 3) := by
    norm_num at hsum
    nlinarith
  have hpi_exp : (23127 / 1000 : ℝ) < Real.exp π := by
    have hsplit : Real.exp π = Real.exp 3 * Real.exp (π - 3) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    nlinarith
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by positivity) (by norm_num; linarith)

private lemma exp_neg_pi_mul_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-π * z.im) < 1 / 4 := by
  have h1 : Real.exp (-π * z.im) ≤ Real.exp (-π / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  exact lt_of_le_of_lt h1 exp_neg_pi_div_two_lt

private lemma exp_neg_two_pi_mul_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-2 * π * z.im) < 4324 / 100000 := by
  have h1 : Real.exp (-2 * π * z.im) ≤ Real.exp (-π) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  exact lt_of_le_of_lt h1 exp_neg_pi_lt

private lemma norm_theta3_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta3 z - 1‖ ≤ 3 * Real.exp (-π * z.im) := by
  have ha := exp_neg_pi_mul_le_of_half_le hz
  have h1 := norm_jacobiTheta_sub_one_le z.2
  have h2 : 2 / (1 - Real.exp (-π * z.im)) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpos : 0 ≤ Real.exp (-π * z.im) := (Real.exp_pos _).le
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos)

private lemma norm_theta4_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta4 z - 1‖ ≤ 3 * Real.exp (-π * z.im) := by
  rw [← theta3_vadd_one]
  have hz' : 1 / 2 ≤ ((1 : ℝ) +ᵥ z).im := by simpa [UpperHalfPlane.vadd_im] using hz
  simpa [UpperHalfPlane.vadd_im] using norm_theta3_sub_one_le_of_half_le hz'

private lemma norm_theta3_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    1 / 4 ≤ ‖theta3 z‖ ∧ ‖theta3 z‖ ≤ 2 := by
  have h1 := norm_theta3_sub_one_le_of_half_le hz
  have ha := exp_neg_pi_mul_le_of_half_le hz
  have hlt : ‖theta3 z - 1‖ < 3 / 4 := by linarith
  constructor
  · have htri := norm_sub_norm_le (1 : ℂ) (theta3 z)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  · have htri := norm_add_le (theta3 z - 1) 1
    simpa using (htri.trans (by rw [norm_one]; linarith))

private lemma norm_theta4_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    1 / 4 ≤ ‖theta4 z‖ ∧ ‖theta4 z‖ ≤ 2 := by
  rw [← theta3_vadd_one]
  exact norm_theta3_bounds_of_half_le (by simpa [UpperHalfPlane.vadd_im] using hz)

private lemma theta2_eq_two_mul_tsum_nat (z : ℍ) :
    theta2 z = 2 * ∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) := by
  rw [theta2_eq_tsum]
  let f : ℤ → ℂ := fun n => cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ))
  have hr_pos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have hr_lt : Real.exp (-π * z.im) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) z.im_pos)
  have hterm : ∀ n : ℤ, ‖f n‖ = Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * z.im) := by
    intro n
    simp only [f, Complex.norm_exp]
    congr 1
    have h1 : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) =
        ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
    ring
  have hle : ∀ n : ℕ, ‖f n‖ ≤ Real.exp (-π * z.im / 4) * Real.exp (-π * z.im) ^ n := by
    intro n
    rw [hterm, Int.cast_natCast, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (1 / 4 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have hpi : 0 < π * z.im := mul_pos Real.pi_pos z.im_pos
    nlinarith
  have hsum_nat : Summable fun n : ℕ => Real.exp (-π * z.im / 4) * Real.exp (-π * z.im) ^ n :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left _
  have hsum_pos : Summable fun n : ℕ => f n :=
    Summable.of_norm_bounded hsum_nat hle
  have hneg_eq : ∀ n : ℕ, f (-(n + 1 : ℕ)) = f n := by
    intro n
    simp only [f]
    congr 1
    push_cast
    ring
  have hsum_int : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_pos, ?_⟩
    rw [← summable_nat_add_iff 1]
    exact hsum_pos.congr fun n => (hneg_eq n).symm
  have h1 := hsum_int.hasSum.nat_add_neg
  have h2 : HasSum (fun n : ℕ => f (n + 1) + f (-(n + 1 : ℕ)))
      (∑' n : ℤ, f n + f 0 - (f 0 + f 0)) := by
    have h' := (hasSum_nat_add_iff' 1).mpr h1
    simpa [Finset.sum_range_one] using h'
  have h3 : HasSum (fun n : ℕ => f (n + 1)) (∑' n : ℕ, f n - f 0) := by
    have h' := (hasSum_nat_add_iff' 1).mpr hsum_pos.hasSum
    simpa [Finset.sum_range_one] using h'
  have h4 : HasSum (fun n : ℕ => f (-(n + 1 : ℕ))) (∑' n : ℕ, f n) :=
    hsum_pos.hasSum.congr_fun hneg_eq
  have heq := (h3.add h4).unique h2
  change ∑' n : ℤ, f n = 2 * ∑' n : ℕ, f n
  linear_combination -heq

private lemma norm_theta2_div_two_exp_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - 1‖ ≤ 2 * Real.exp (-2 * π * z.im) := by
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hq_lt : Real.exp (-2 * π * z.im) < 1 / 20 := by
    linarith [exp_neg_two_pi_mul_le_of_half_le hz]
  let g : ℕ → ℂ := fun n => cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (z : ℂ))
  have hg_norm : ∀ n : ℕ, ‖g n‖ = Real.exp (-π * ((n : ℝ) * ((n : ℝ) + 1)) * z.im) := by
    intro n
    simp only [g, Complex.norm_exp]
    congr 1
    have h1 : (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (z : ℂ)) =
        ((π * ((n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
    ring
  have hg_le : ∀ n : ℕ, ‖g n‖ ≤ Real.exp (-2 * π * z.im) ^ n := by
    intro n
    rw [hg_norm, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hpi : 0 < π * z.im := mul_pos Real.pi_pos z.im_pos
    have hnn : (2 : ℝ) * n ≤ (n : ℝ) * ((n : ℝ) + 1) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        nlinarith
    nlinarith
  have hsum_g : Summable g :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hq_pos.le (by linarith)) hg_le
  have hfact : theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) = ∑' n : ℕ, g n := by
    rw [theta2_eq_two_mul_tsum_nat]
    have hexp_ne : cexp (π * I * (z : ℂ) / 4) ≠ 0 := Complex.exp_ne_zero _
    have hdiv : 2 * (∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ))) /
        (2 * cexp (π * I * (z : ℂ) / 4)) =
        (cexp (π * I * (z : ℂ) / 4))⁻¹ *
          ∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) := by
      rw [mul_div_mul_left _ _ (two_ne_zero' ℂ), div_eq_inv_mul]
    rw [hdiv, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring
  have hsub : (∑' n : ℕ, g n) - 1 = ∑' n : ℕ, g (n + 1) := by
    have h := hsum_g.tsum_eq_zero_add
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0] at h
    linear_combination h
  rw [hfact, hsub]
  have hsum_tail : Summable fun n : ℕ => Real.exp (-2 * π * z.im) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq_pos.le (by linarith))
  have htail_norm : Summable fun n : ℕ => ‖g (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hg_le (n + 1)) hsum_tail
  calc ‖∑' n : ℕ, g (n + 1)‖
      ≤ ∑' n : ℕ, ‖g (n + 1)‖ := norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' n : ℕ, Real.exp (-2 * π * z.im) ^ (n + 1) :=
        htail_norm.tsum_le_tsum (fun n => hg_le (n + 1)) hsum_tail
    _ = Real.exp (-2 * π * z.im) / (1 - Real.exp (-2 * π * z.im)) := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le (by linarith)]
        ring
    _ ≤ 2 * Real.exp (-2 * π * z.im) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith

private lemma norm_theta2_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta2 z‖ ≤ 3 * Real.exp (-π * z.im / 4) := by
  have ha := exp_neg_pi_mul_le_of_half_le hz
  have h1 := norm_theta2_le z
  have h2 : 2 * Real.exp (-π * z.im / 4) / (1 - Real.exp (-π * z.im)) ≤
      3 * Real.exp (-π * z.im / 4) := by
    rw [div_le_iff₀ (by linarith)]
    have hpos : 0 < Real.exp (-π * z.im / 4) := Real.exp_pos _
    nlinarith
  exact h1.trans h2

private lemma norm_theta2_ge_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-π * z.im / 4) ≤ ‖theta2 z‖ := by
  have h1 := norm_theta2_div_two_exp_sub_one_le_of_half_le hz
  have hq := exp_neg_two_pi_mul_le_of_half_le hz
  have hlt : ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - 1‖ < 1 / 2 := by linarith
  have hge : 1 / 2 ≤ ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)))
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hnorm_exp : ‖cexp (π * I * (z : ℂ) / 4)‖ = Real.exp (-π * z.im / 4) := by
    rw [Complex.norm_exp]
    congr 1
    have : (π * I * (z : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
    ring
  rw [norm_div, norm_mul, Complex.norm_ofNat, hnorm_exp,
    le_div_iff₀ (by positivity)] at hge
  linarith

private lemma norm_discriminant_ge_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im) ≤ ‖ModularForm.discriminant z‖ := by
  rw [discriminant_eq_theta, norm_div, Complex.norm_ofNat, norm_pow, norm_mul, norm_mul]
  have h2 := norm_theta2_ge_of_half_le hz
  have h3 := (norm_theta3_bounds_of_half_le hz).1
  have h4 := (norm_theta4_bounds_of_half_le hz).1
  have hpow : (Real.exp (-π * z.im / 4) * (1 / 4) * (1 / 4)) ^ 8 ≤
      (‖theta2 z‖ * ‖theta3 z‖ * ‖theta4 z‖) ^ 8 := by
    gcongr
  have heq : (Real.exp (-π * z.im / 4) * (1 / 4) * (1 / 4)) ^ 8 / 256 =
      (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im) := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have harg : (8 : ℕ) * (-π * z.im / 4) = -2 * π * z.im := by push_cast; ring
    rw [harg]
    norm_num
    ring
  rw [← heq]
  exact div_le_div_of_nonneg_right hpow (by norm_num)

private lemma norm_theta3_sub_one_sub_two_exp_le {w : ℍ} (hw : 1 / 2 ≤ w.im) :
    ‖theta3 w - 1 - 2 * cexp (π * I * (w : ℂ))‖ ≤ 3 * Real.exp (-2 * π * w.im) := by
  have ha_pos : 0 < Real.exp (-π * w.im) := Real.exp_pos _
  have ha_lt : Real.exp (-π * w.im) < 1 / 4 := exp_neg_pi_mul_le_of_half_le hw
  have hsq_exp : Real.exp (-π * w.im) ^ 2 = Real.exp (-2 * π * w.im) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsum := hasSum_nat_jacobiTheta w.2
  have htail : HasSum (fun n : ℕ => cexp (π * I * ((n : ℂ) + 2) ^ 2 * (w : ℂ)))
      ((theta3 w - 1) / 2 - cexp (π * I * (w : ℂ))) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, mul_one] at h1
    refine h1.congr_fun fun n => ?_
    congr 2; push_cast; ring
  have hle : ∀ n : ℕ, ‖cexp (π * I * ((n : ℂ) + 2) ^ 2 * (w : ℂ))‖ ≤
      Real.exp (-2 * π * w.im) ^ (n + 2) := by
    intro n
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hre : (π * I * ((n : ℂ) + 2) ^ 2 * (w : ℂ)).re = -π * ((n : ℝ) + 2) ^ 2 * w.im := by
      have : (π * I * ((n : ℂ) + 2) ^ 2 * (w : ℂ)) =
          ((π * ((n : ℝ) + 2) ^ 2 : ℝ) : ℂ) * (I * (w : ℂ)) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
    rw [hre]
    have hpi : 0 < π * w.im := mul_pos Real.pi_pos w.im_pos
    have hquad : (2 : ℝ) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    push_cast; nlinarith
  have hgeom : Summable fun n : ℕ => Real.exp (-2 * π * w.im) ^ (n + 2) :=
    (summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [← hsq_exp]; nlinarith))
  have hnorm_sum : Summable fun n : ℕ => ‖cexp (π * I * ((n : ℂ) + 2) ^ 2 * (w : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  have heq : theta3 w - 1 - 2 * cexp (π * I * (w : ℂ)) =
      2 * ∑' n : ℕ, cexp (π * I * ((n : ℂ) + 2) ^ 2 * (w : ℂ)) := by
    rw [htail.tsum_eq]; ring
  rw [heq, norm_mul, Complex.norm_ofNat]
  have hts := (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hle hgeom)
  have hq_lt : Real.exp (-2 * π * w.im) < 1 / 16 := by rw [← hsq_exp]; nlinarith
  have hval : ∑' n : ℕ, Real.exp (-2 * π * w.im) ^ (n + 2) =
      Real.exp (-2 * π * w.im) ^ 2 / (1 - Real.exp (-2 * π * w.im)) := by
    simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
    ring
  rw [hval] at hts
  have hq_pos : 0 < Real.exp (-2 * π * w.im) := Real.exp_pos _
  have hdiv : Real.exp (-2 * π * w.im) ^ 2 / (1 - Real.exp (-2 * π * w.im)) ≤
      (3 / 2) * Real.exp (-2 * π * w.im) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

private lemma norm_theta3_pow_four_add_theta4_pow_four_sub_two_le_of_half_le
    {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta3 z ^ 4 + theta4 z ^ 4 - 2‖ ≤ 200 * Real.exp (-2 * π * z.im) := by
  have ha_pos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have ha_lt : Real.exp (-π * z.im) < 1 / 4 := exp_neg_pi_mul_le_of_half_le hz
  have hsq_exp : Real.exp (-π * z.im) ^ 2 = Real.exp (-2 * π * z.im) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hR3 := norm_theta3_sub_one_sub_two_exp_le hz
  have hR4 : ‖theta4 z - 1 + 2 * cexp (π * I * (z : ℂ))‖ ≤ 3 * Real.exp (-2 * π * z.im) := by
    have hz' : 1 / 2 ≤ ((1 : ℝ) +ᵥ z).im := by simpa [UpperHalfPlane.vadd_im] using hz
    have h := norm_theta3_sub_one_sub_two_exp_le hz'
    have hv : cexp (π * I * (((1 : ℝ) +ᵥ z : ℍ) : ℂ)) = -cexp (π * I * (z : ℂ)) := by
      have hz1 : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = 1 + (z : ℂ) := by simp [UpperHalfPlane.coe_vadd]
      rw [hz1, mul_add, Complex.exp_add, mul_one, Complex.exp_pi_mul_I]
      ring
    rw [theta3_vadd_one, hv, UpperHalfPlane.vadd_im] at h
    simpa [sub_eq_add_neg] using h
  set x := theta3 z - 1
  set y := theta4 z - 1
  have hx : ‖x‖ ≤ 3 * Real.exp (-π * z.im) := norm_theta3_sub_one_le_of_half_le hz
  have hy : ‖y‖ ≤ 3 * Real.exp (-π * z.im) := norm_theta4_sub_one_le_of_half_le hz
  have hxy : ‖x + y‖ ≤ 6 * Real.exp (-2 * π * z.im) := by
    have hsplit : x + y =
        (theta3 z - 1 - 2 * cexp (π * I * (z : ℂ))) +
          (theta4 z - 1 + 2 * cexp (π * I * (z : ℂ))) := by ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hexpand : theta3 z ^ 4 + theta4 z ^ 4 - 2 =
      4 * (x + y) + 6 * (x ^ 2 + y ^ 2) + 4 * (x ^ 3 + y ^ 3) + (x ^ 4 + y ^ 4) := by
    simp only [x, y]; ring
  rw [hexpand]
  have hn2 : ‖x ^ 2 + y ^ 2‖ ≤ 18 * Real.exp (-2 * π * z.im) := by
    calc ‖x ^ 2 + y ^ 2‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
            have := norm_add_le (x ^ 2) (y ^ 2); rwa [norm_pow, norm_pow] at this
      _ ≤ (3 * Real.exp (-π * z.im)) ^ 2 + (3 * Real.exp (-π * z.im)) ^ 2 := by gcongr
      _ = 18 * Real.exp (-2 * π * z.im) := by rw [← hsq_exp]; ring
  have hn3 : ‖x ^ 3 + y ^ 3‖ ≤ 14 * Real.exp (-2 * π * z.im) := by
    calc ‖x ^ 3 + y ^ 3‖ ≤ ‖x‖ ^ 3 + ‖y‖ ^ 3 := by
            have := norm_add_le (x ^ 3) (y ^ 3); rwa [norm_pow, norm_pow] at this
      _ ≤ (3 * Real.exp (-π * z.im)) ^ 3 + (3 * Real.exp (-π * z.im)) ^ 3 := by gcongr
      _ = 54 * Real.exp (-π * z.im) * Real.exp (-π * z.im) ^ 2 := by ring
      _ ≤ 54 * (1 / 4) * Real.exp (-π * z.im) ^ 2 := by gcongr
      _ ≤ 14 * Real.exp (-2 * π * z.im) := by rw [← hsq_exp]; nlinarith
  have hn4 : ‖x ^ 4 + y ^ 4‖ ≤ 12 * Real.exp (-2 * π * z.im) := by
    calc ‖x ^ 4 + y ^ 4‖ ≤ ‖x‖ ^ 4 + ‖y‖ ^ 4 := by
            have := norm_add_le (x ^ 4) (y ^ 4); rwa [norm_pow, norm_pow] at this
      _ ≤ (3 * Real.exp (-π * z.im)) ^ 4 + (3 * Real.exp (-π * z.im)) ^ 4 := by gcongr
      _ = 162 * Real.exp (-π * z.im) ^ 2 * Real.exp (-π * z.im) ^ 2 := by ring
      _ ≤ 162 * (1 / 4) ^ 2 * Real.exp (-π * z.im) ^ 2 := by gcongr
      _ ≤ 12 * Real.exp (-2 * π * z.im) := by rw [← hsq_exp]; nlinarith
  calc ‖4 * (x + y) + 6 * (x ^ 2 + y ^ 2) + 4 * (x ^ 3 + y ^ 3) + (x ^ 4 + y ^ 4)‖
      ≤ ‖4 * (x + y)‖ + ‖6 * (x ^ 2 + y ^ 2)‖ + ‖4 * (x ^ 3 + y ^ 3)‖ + ‖x ^ 4 + y ^ 4‖ := by
        linarith [norm_add_le (4 * (x + y) + 6 * (x ^ 2 + y ^ 2) + 4 * (x ^ 3 + y ^ 3))
          (x ^ 4 + y ^ 4),
          norm_add_le (4 * (x + y) + 6 * (x ^ 2 + y ^ 2)) (4 * (x ^ 3 + y ^ 3)),
          norm_add_le (4 * (x + y)) (6 * (x ^ 2 + y ^ 2))]
    _ = 4 * ‖x + y‖ + 6 * ‖x ^ 2 + y ^ 2‖ + 4 * ‖x ^ 3 + y ^ 3‖ + ‖x ^ 4 + y ^ 4‖ := by
        simp only [norm_mul, Complex.norm_ofNat]
    _ ≤ 200 * Real.exp (-2 * π * z.im) := by linarith

private lemma nat_pow_six_le_64_mul_12_pow (n : ℕ) :
    (n + 2 : ℝ) ^ 6 ≤ 64 * (12 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 2 : ℕ) : ℝ) ^ 6 ≤ 12 * ((k + 2 : ℕ) : ℝ) ^ 6 := by
      have hk : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hratio : ((k + 1 + 2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((k + 1 + 2 : ℕ) : ℝ) ^ 6
          ≤ ((3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ)) ^ 6 := by gcongr
        _ = (729 / 64 : ℝ) * ((k + 2 : ℕ) : ℝ) ^ 6 := by ring
        _ ≤ 12 * ((k + 2 : ℕ) : ℝ) ^ 6 := by gcongr; norm_num
    have hcast1 : ((k + 1 : ℕ) + 2 : ℝ) = ((k + 1 + 2 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1]
    calc ((k + 1 + 2 : ℕ) : ℝ) ^ 6 ≤ 12 * ((k + 2 : ℕ) : ℝ) ^ 6 := hstep
      _ = 12 * ((k : ℝ) + 2) ^ 6 := by rw [hcast2]
      _ ≤ 12 * (64 * (12 : ℝ) ^ k) := by gcongr
      _ = 64 * (12 : ℝ) ^ (k + 1) := by ring

private lemma norm_tsum_sigma_tail_le {k : ℕ} (hk : k ≤ 5) {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2)‖ ≤ 160 * Real.exp (-4 * π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]
    congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
    ring
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have hq_lt : ‖q‖ < 4324 / 100000 := by rw [hqn]; exact exp_neg_two_pi_mul_le_of_half_le hz
  have h12q : 12 * ‖q‖ < 3 / 5 := by linarith
  have hle : ∀ n : ℕ,
      ‖(ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖ ≤
        64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n := by
    intro n
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hsig : (ArithmeticFunction.sigma k (n + 2) : ℝ) ≤ (n + 2 : ℝ) ^ 6 := by
      have h1 : ArithmeticFunction.sigma k (n + 2) ≤ (n + 2) ^ (k + 1) :=
        ArithmeticFunction.sigma_le_pow_succ k (n + 2)
      have h2 : (n + 2) ^ (k + 1) ≤ (n + 2) ^ 6 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h1.trans h2
    have h6 := nat_pow_six_le_64_mul_12_pow n
    calc (ArithmeticFunction.sigma k (n + 2) : ℝ) * ‖q‖ ^ (n + 2)
        ≤ (64 * (12 : ℝ) ^ n) * ‖q‖ ^ (n + 2) := by
            gcongr; exact hsig.trans h6
      _ = 64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n := by rw [pow_add, mul_pow]; ring
  have hgeom : Summable fun n : ℕ => 64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hns : Summable fun n : ℕ => ‖(ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  have hsq : ‖q‖ ^ 2 = Real.exp (-4 * π * z.im) := by
    rw [hqn, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖
      ≤ ∑' n : ℕ, ‖(ArithmeticFunction.sigma k (n + 2) : ℂ) * q ^ (n + 2)‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, 64 * ‖q‖ ^ 2 * (12 * ‖q‖) ^ n := hns.tsum_le_tsum hle hgeom
    _ = 64 * ‖q‖ ^ 2 / (1 - 12 * ‖q‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]; ring
    _ ≤ 160 * ‖q‖ ^ 2 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ‖q‖]
    _ = 160 * Real.exp (-4 * π * z.im) := by rw [hsq]

private lemma E2_sub_lin_eq_tail (z : ℍ) :
    E2 z - (1 - 24 * cexp (2 * π * I * (z : ℂ))) =
      -24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2) := by
  rw [E2_eq_tsum_cexp]
  have hS : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 2) (by norm_num) z)
  rw [tsum_pnat_eq_tsum_succ (f := fun n =>
    (ArithmeticFunction.sigma 1 n : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ n),
    hS.tsum_eq_zero_add]
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]
  ring

private lemma E₄_sub_lin_eq_tail (z : ℍ) :
    E₄ z - (1 + 240 * cexp (2 * π * I * (z : ℂ))) =
      240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have hcoeff : (2 * ((4 : ℕ) : ℂ) / (bernoulli 4 : ℂ)) = -240 := by
    rw [hb4]; push_cast; norm_num
  change E (by norm_num : 3 ≤ 4) z - _ = _
  rw [h, hcoeff]
  simp_rw [zpow_natCast]
  have hS : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 4) (by norm_num) z)
  rw [tsum_pnat_eq_tsum_succ (f := fun n =>
    (ArithmeticFunction.sigma 3 n : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ n),
    hS.tsum_eq_zero_add]
  have hs1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
  simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]
  ring

private lemma E₆_sub_lin_eq_tail (z : ℍ) :
    E₆ z - (1 - 504 * cexp (2 * π * I * (z : ℂ))) =
      -504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 2) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ z
  have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
  have hcoeff : (2 * ((6 : ℕ) : ℂ) / (bernoulli 6 : ℂ)) = 504 := by
    rw [hb6]; push_cast; norm_num
  change E (by norm_num : 3 ≤ 6) z - _ = _
  rw [h, hcoeff]
  simp_rw [zpow_natCast]
  have hS : Summable fun n : ℕ =>
      (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 6) (by norm_num) z)
  rw [tsum_pnat_eq_tsum_succ (f := fun n =>
    (ArithmeticFunction.sigma 5 n : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ n),
    hS.tsum_eq_zero_add]
  have hs1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
  simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]
  ring

/-- Uniform exponential decay of `φ₀(z)` on `{Im z ≥ 1/2}`. -/
theorem exists_bound_phi0_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖phi0 z‖ ≤ C * Real.exp (-2 * π * z.im) := by
  refine ⟨(2 : ℝ) ^ 40 * (100000 : ℝ) ^ 2, by positivity, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hq_lt : Real.exp (-2 * π * z.im) < 1 / 20 := by
    linarith [exp_neg_two_pi_mul_le_of_half_le hz]
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hsq : Real.exp (-4 * π * z.im) = Real.exp (-2 * π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ht2 : ‖E2 z - (1 - 24 * q)‖ ≤ 24 * 160 * Real.exp (-4 * π * z.im) := by
    rw [E2_sub_lin_eq_tail, norm_mul, norm_neg, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail_le (k := 1) (by norm_num) hz
    linarith
  have ht4 : ‖E₄ z - (1 + 240 * q)‖ ≤ 240 * 160 * Real.exp (-4 * π * z.im) := by
    rw [E₄_sub_lin_eq_tail, norm_mul, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail_le (k := 3) (by norm_num) hz
    linarith
  have ht6 : ‖E₆ z - (1 - 504 * q)‖ ≤ 504 * 160 * Real.exp (-4 * π * z.im) := by
    rw [E₆_sub_lin_eq_tail, norm_mul, norm_neg, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail_le (k := 5) (by norm_num) hz
    linarith
  have hE2_sub : ‖E2 z - 1‖ ≤ 300 * Real.exp (-2 * π * z.im) := by
    have h := norm_add_le (E2 z - (1 - 24 * q)) (-24 * q)
    have heq : E2 z - 1 = (E2 z - (1 - 24 * q)) + (-24 * q) := by ring
    rw [heq]
    rw [norm_mul, norm_neg, Complex.norm_ofNat, hqn] at h
    rw [hsq] at ht2; nlinarith
  have hE4_sub : ‖E₄ z - 1‖ ≤ 2500 * Real.exp (-2 * π * z.im) := by
    have h := norm_add_le (E₄ z - (1 + 240 * q)) (240 * q)
    have heq : E₄ z - 1 = (E₄ z - (1 + 240 * q)) + 240 * q := by ring
    rw [heq]
    rw [norm_mul, Complex.norm_ofNat, hqn] at h
    rw [hsq] at ht4; nlinarith
  have hE6_sub : ‖E₆ z - 1‖ ≤ 5000 * Real.exp (-2 * π * z.im) := by
    have h := norm_add_le (E₆ z - (1 - 504 * q)) (-504 * q)
    have heq : E₆ z - 1 = (E₆ z - (1 - 504 * q)) + (-504 * q) := by ring
    rw [heq]
    rw [norm_mul, norm_neg, Complex.norm_ofNat, hqn] at h
    rw [hsq] at ht6; nlinarith
  have hE4_norm : ‖E₄ z‖ ≤ 130 := by
    have h := norm_add_le (E₄ z - 1) 1
    simp only [sub_add_cancel, norm_one] at h
    nlinarith
  have hnum : ‖E2 z * E₄ z - E₆ z‖ ≤ 100000 * Real.exp (-2 * π * z.im) := by
    have heq : E2 z * E₄ z - E₆ z = (E2 z - 1) * E₄ z + (E₄ z - 1) - (E₆ z - 1) := by ring
    rw [heq]
    have h1 := norm_sub_le ((E2 z - 1) * E₄ z + (E₄ z - 1)) (E₆ z - 1)
    have h2 := norm_add_le ((E2 z - 1) * E₄ z) (E₄ z - 1)
    rw [norm_mul] at h2
    have h3 : ‖E2 z - 1‖ * ‖E₄ z‖ ≤ 300 * Real.exp (-2 * π * z.im) * 130 := by gcongr
    linarith
  unfold phi0
  rw [norm_div, norm_pow]
  have hΔ := norm_discriminant_ge_of_half_le hz
  have hΔ_pos : 0 < ‖ModularForm.discriminant z‖ :=
    norm_pos_iff.mpr (ModularForm.discriminant_ne_zero z)
  calc ‖E2 z * E₄ z - E₆ z‖ ^ 2 / ‖ModularForm.discriminant z‖
      ≤ (100000 * Real.exp (-2 * π * z.im)) ^ 2 /
          ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) := by gcongr
    _ = (2 : ℝ) ^ 40 * (100000 : ℝ) ^ 2 * Real.exp (-2 * π * z.im) := by field_simp

/-- Uniform exponential convergence `φ₋₂(z) → 720` on `{Im z ≥ 1/2}`. -/
theorem exists_bound_phiM2_sub_720_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖phiM2 z - 720‖ ≤ C * Real.exp (-π * z.im) := by
  have hΔq : ∀ z : ℍ, 1 / 2 ≤ z.im →
      ‖ModularForm.discriminant z / cexp (2 * π * I * (z : ℂ)) - 1‖ ≤
        (17 * (8 : ℝ) ^ 8) * Real.exp (-π * z.im) := by
    intro z hz
    set w2 := theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))
    have hw2_sub : ‖w2 - 1‖ ≤ 2 * Real.exp (-2 * π * z.im) :=
      norm_theta2_div_two_exp_sub_one_le_of_half_le hz
    have hq_lt : Real.exp (-2 * π * z.im) < 1 / 20 := by
      linarith [exp_neg_two_pi_mul_le_of_half_le hz]
    have ha_lt : Real.exp (-π * z.im) < 1 / 4 := exp_neg_pi_mul_le_of_half_le hz
    have ha_pos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
    have hsq : Real.exp (-2 * π * z.im) = Real.exp (-π * z.im) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hw2_sub' : ‖w2 - 1‖ ≤ 2 * Real.exp (-π * z.im) := by
      rw [hsq] at hw2_sub; nlinarith
    have hw2_le : ‖w2‖ ≤ 2 := by
      have h := norm_add_le (w2 - 1) 1; simp only [sub_add_cancel, norm_one] at h; linarith
    have h3_sub := norm_theta3_sub_one_le_of_half_le hz
    have h4_sub := norm_theta4_sub_one_le_of_half_le hz
    have h3_le := (norm_theta3_bounds_of_half_le hz).2
    have h4_le := (norm_theta4_bounds_of_half_le hz).2
    have hprod_eq : ModularForm.discriminant z / cexp (2 * π * I * (z : ℂ)) =
        (w2 * theta3 z * theta4 z) ^ 8 := by
      rw [discriminant_eq_theta]
      have hexp8 : cexp (2 * π * I * (z : ℂ)) = cexp (π * I * (z : ℂ) / 4) ^ 8 := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hexp_ne : cexp (π * I * (z : ℂ) / 4) ≠ 0 := Complex.exp_ne_zero _
      rw [hexp8]
      simp only [w2]
      field_simp
      ring
    set u := w2 * theta3 z * theta4 z
    have hu_sub : ‖u - 1‖ ≤ 17 * Real.exp (-π * z.im) := by
      have heq : u - 1 = (w2 - 1) * theta3 z * theta4 z + (theta3 z - 1) * theta4 z +
          (theta4 z - 1) := by simp only [u]; ring
      rw [heq]
      have h1 := norm_add_le ((w2 - 1) * theta3 z * theta4 z + (theta3 z - 1) * theta4 z)
        (theta4 z - 1)
      have h2 := norm_add_le ((w2 - 1) * theta3 z * theta4 z) ((theta3 z - 1) * theta4 z)
      rw [norm_mul, norm_mul, norm_mul] at h2
      have h3 : ‖w2 - 1‖ * ‖theta3 z‖ * ‖theta4 z‖ ≤ 2 * Real.exp (-π * z.im) * 2 * 2 := by gcongr
      have h4 : ‖theta3 z - 1‖ * ‖theta4 z‖ ≤ 3 * Real.exp (-π * z.im) * 2 := by gcongr
      linarith
    have hu_le : ‖u‖ ≤ 8 := by
      rw [show ‖u‖ = ‖w2‖ * ‖theta3 z‖ * ‖theta4 z‖ by simp only [u, norm_mul]]
      calc ‖w2‖ * ‖theta3 z‖ * ‖theta4 z‖ ≤ 2 * 2 * 2 := by gcongr
        _ = 8 := by norm_num
    have hpow_sub : ‖u ^ 8 - 1‖ ≤ 8 ^ 8 * ‖u - 1‖ := by
      have hfac : u ^ 8 - 1 = (u - 1) * (∑ i ∈ Finset.range 8, u ^ i) := by
        rw [mul_comm]
        simpa [one_pow] using (geom_sum₂_mul u 1 8).symm
      rw [hfac, norm_mul]
      have hsum : ‖∑ i ∈ Finset.range 8, u ^ i‖ ≤ 8 ^ 8 := by
        calc ‖∑ i ∈ Finset.range 8, u ^ i‖
            ≤ ∑ i ∈ Finset.range 8, ‖u ^ i‖ := norm_sum_le _ _
          _ ≤ ∑ _i ∈ Finset.range 8, (8 : ℝ) ^ 7 := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_pow]
              have hi7 : i ≤ 7 := by have := Finset.mem_range.mp hi; omega
              calc ‖u‖ ^ i ≤ 8 ^ i := pow_le_pow_left₀ (norm_nonneg _) hu_le i
                _ ≤ 8 ^ 7 := pow_le_pow_right₀ (by norm_num) hi7
          _ = 8 ^ 8 := by norm_num
      calc ‖u - 1‖ * ‖∑ i ∈ Finset.range 8, u ^ i‖
          ≤ ‖u - 1‖ * 8 ^ 8 := by gcongr
        _ = 8 ^ 8 * ‖u - 1‖ := by ring
    rw [hprod_eq]
    calc ‖u ^ 8 - 1‖ ≤ 8 ^ 8 * ‖u - 1‖ := hpow_sub
      _ ≤ 8 ^ 8 * (17 * Real.exp (-π * z.im)) := by gcongr
      _ = (17 * (8 : ℝ) ^ 8) * Real.exp (-π * z.im) := by ring
  refine ⟨(2 : ℝ) ^ 40 * (720 * (17 * (8 : ℝ) ^ 8) + 200000000), by positivity, fun z hz => ?_⟩
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have ha_pos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have ha_lt : Real.exp (-π * z.im) < 1 / 4 := exp_neg_pi_mul_le_of_half_le hz
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hq_lt : Real.exp (-2 * π * z.im) < 1 / 20 := by
    linarith [exp_neg_two_pi_mul_le_of_half_le hz]
  have hsq2 : Real.exp (-2 * π * z.im) = Real.exp (-π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq4 : Real.exp (-4 * π * z.im) = Real.exp (-2 * π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ht2 : ‖E2 z - (1 - 24 * q)‖ ≤ 24 * 160 * Real.exp (-4 * π * z.im) := by
    rw [E2_sub_lin_eq_tail, norm_mul, norm_neg, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail_le (k := 1) (by norm_num) hz
    linarith
  have ht4 : ‖E₄ z - (1 + 240 * q)‖ ≤ 240 * 160 * Real.exp (-4 * π * z.im) := by
    rw [E₄_sub_lin_eq_tail, norm_mul, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail_le (k := 3) (by norm_num) hz
    linarith
  have ht6 : ‖E₆ z - (1 - 504 * q)‖ ≤ 504 * 160 * Real.exp (-4 * π * z.im) := by
    rw [E₆_sub_lin_eq_tail, norm_mul, norm_neg, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail_le (k := 5) (by norm_num) hz
    linarith
  have hE4_sub : ‖E₄ z - 1‖ ≤ 2500 * Real.exp (-2 * π * z.im) := by
    have h := norm_add_le (E₄ z - (1 + 240 * q)) (240 * q)
    have heq : E₄ z - 1 = (E₄ z - (1 + 240 * q)) + 240 * q := by ring
    rw [heq]
    rw [norm_mul, Complex.norm_ofNat, hqn] at h
    rw [hsq4] at ht4; nlinarith
  have hE4_norm : ‖E₄ z‖ ≤ 130 := by
    have h := norm_add_le (E₄ z - 1) 1
    simp only [sub_add_cancel, norm_one] at h; nlinarith
  set r2 := E2 z - (1 - 24 * q)
  set r4 := E₄ z - (1 + 240 * q)
  set r6 := E₆ z - (1 - 504 * q)
  have hdiff_720 : ‖E2 z * E₄ z - E₆ z - 720 * q‖ ≤ 1000000 * Real.exp (-4 * π * z.im) := by
    have heq : E2 z * E₄ z - E₆ z - 720 * q =
        r2 * E₄ z + (1 - 24 * q) * r4 - r6 - 5760 * q ^ 2 := by
      simp only [r2, r4, r6]; ring
    rw [heq]
    have h124 : ‖(1 : ℂ) - 24 * q‖ ≤ 3 := by
      have h := norm_sub_le (1 : ℂ) (24 * q)
      rw [norm_one, norm_mul, Complex.norm_ofNat, hqn] at h; linarith
    have h1 := norm_sub_le (r2 * E₄ z + (1 - 24 * q) * r4 - r6) (5760 * q ^ 2)
    have h2 := norm_sub_le (r2 * E₄ z + (1 - 24 * q) * r4) r6
    have h3 := norm_add_le (r2 * E₄ z) ((1 - 24 * q) * r4)
    have hm1 : ‖r2 * E₄ z‖ ≤ 24 * 160 * Real.exp (-4 * π * z.im) * 130 := by
      rw [norm_mul]; gcongr
    have hm2 : ‖(1 - 24 * q) * r4‖ ≤ 3 * (240 * 160 * Real.exp (-4 * π * z.im)) := by
      rw [norm_mul]; gcongr
    have hm3 : ‖(5760 : ℂ) * q ^ 2‖ = 5760 * Real.exp (-4 * π * z.im) := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow, hqn, hsq4]
    have hq4_pos : 0 < Real.exp (-4 * π * z.im) := Real.exp_pos _
    linarith
  have hnum_720 : ‖E₄ z * (E2 z * E₄ z - E₆ z) - 720 * q‖ ≤
      200000000 * Real.exp (-4 * π * z.im) := by
    have heq : E₄ z * (E2 z * E₄ z - E₆ z) - 720 * q =
        E₄ z * (E2 z * E₄ z - E₆ z - 720 * q) + 720 * (E₄ z - 1) * q := by ring
    rw [heq]
    have h1 := norm_add_le (E₄ z * (E2 z * E₄ z - E₆ z - 720 * q)) (720 * (E₄ z - 1) * q)
    have hm1 : ‖E₄ z * (E2 z * E₄ z - E₆ z - 720 * q)‖ ≤
        130 * (1000000 * Real.exp (-4 * π * z.im)) := by rw [norm_mul]; gcongr
    have hm2 : ‖(720 : ℂ) * (E₄ z - 1) * q‖ ≤
        720 * (2500 * Real.exp (-2 * π * z.im)) * Real.exp (-2 * π * z.im) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, hqn]; gcongr
    rw [hsq4] at hm1 ⊢
    nlinarith
  have hΔ := norm_discriminant_ge_of_half_le hz
  have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hsplit : phiM2 z - 720 =
      ((E₄ z * (E2 z * E₄ z - E₆ z) - 720 * q) -
        720 * q * (ModularForm.discriminant z / q - 1)) / ModularForm.discriminant z := by
    unfold phiM2
    field_simp
    ring
  rw [hsplit, norm_div]
  have htop : ‖(E₄ z * (E2 z * E₄ z - E₆ z) - 720 * q) -
      720 * q * (ModularForm.discriminant z / q - 1)‖ ≤
      (720 * (17 * (8 : ℝ) ^ 8) + 200000000) * Real.exp (-π * z.im) * Real.exp (-2 * π * z.im) := by
    have h1 := norm_sub_le (E₄ z * (E2 z * E₄ z - E₆ z) - 720 * q)
      (720 * q * (ModularForm.discriminant z / q - 1))
    have h2 : ‖720 * q * (ModularForm.discriminant z / q - 1)‖ ≤
        720 * Real.exp (-2 * π * z.im) * ((17 * (8 : ℝ) ^ 8) * Real.exp (-π * z.im)) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, hqn]
      have h3 := hΔq z hz
      gcongr
    have h4 : Real.exp (-4 * π * z.im) ≤ Real.exp (-π * z.im) * Real.exp (-2 * π * z.im) := by
      rw [hsq4, sq, hsq2]; nlinarith
    nlinarith
  calc ‖(E₄ z * (E2 z * E₄ z - E₆ z) - 720 * q) -
          720 * q * (ModularForm.discriminant z / q - 1)‖ / ‖ModularForm.discriminant z‖
      ≤ ((720 * (17 * (8 : ℝ) ^ 8) + 200000000) * Real.exp (-π * z.im) *
          Real.exp (-2 * π * z.im)) / ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) := by
        gcongr
    _ = (2 : ℝ) ^ 40 * (720 * (17 * (8 : ℝ) ^ 8) + 200000000) * Real.exp (-π * z.im) := by
        field_simp

/-- Uniform exponential bound on `φ₋₄(z)` on `{Im z ≥ 1/2}`. -/
theorem exists_bound_phiM4_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖phiM4 z‖ ≤ C * Real.exp (2 * π * z.im) := by
  refine ⟨(2 : ℝ) ^ 40 * (5000 : ℝ) ^ 2, by positivity, fun z hz => ?_⟩
  have h2 := norm_theta2_le_of_half_le hz
  have h3 := (norm_theta3_bounds_of_half_le hz).2
  have h4 := (norm_theta4_bounds_of_half_le hz).2
  have h2le : ‖theta2 z‖ ≤ 3 := by
    have : Real.exp (-π * z.im / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hE4 : ‖E₄ z‖ ≤ 5000 := by
    rw [E₄_eq_theta, norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le (theta2 z ^ 8 + theta3 z ^ 8) (theta4 z ^ 8)
    have h2' := norm_add_le (theta2 z ^ 8) (theta3 z ^ 8)
    simp only [norm_pow] at h1 h2'
    have hp2 : ‖theta2 z‖ ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h2le 8
    have hp3 : ‖theta3 z‖ ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h3 8
    have hp4 : ‖theta4 z‖ ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h4 8
    norm_num at hp2 hp3 hp4
    linarith
  unfold phiM4
  rw [norm_div, norm_pow]
  have hΔ := norm_discriminant_ge_of_half_le hz
  have hpos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  calc ‖E₄ z‖ ^ 2 / ‖ModularForm.discriminant z‖
      ≤ 5000 ^ 2 / ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) := by gcongr
    _ = (2 : ℝ) ^ 40 * (5000 : ℝ) ^ 2 * Real.exp (2 * π * z.im) := by
        rw [show -2 * π * z.im = -(2 * π * z.im) by ring, Real.exp_neg]
        field_simp

/-- Uniform exponential decay of `ψ_I(z)` on `{Im z ≥ 1/2}`. -/
theorem exists_bound_psiI_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiI z‖ ≤ C * Real.exp (-π * z.im) := by
  refine ⟨(2 : ℝ) ^ 40 * 10000000, by positivity, fun z hz => ?_⟩
  have h2 := norm_theta2_le_of_half_le hz
  have h3 := norm_theta3_bounds_of_half_le hz
  have h4 := norm_theta4_bounds_of_half_le hz
  have h2le : ‖theta2 z‖ ≤ 3 := by
    have : Real.exp (-π * z.im / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have h2_4 : ‖theta2 z ^ 4‖ ≤ 81 * Real.exp (-π * z.im) := by
    rw [norm_pow]
    calc ‖theta2 z‖ ^ 4 ≤ (3 * Real.exp (-π * z.im / 4)) ^ 4 := by gcongr
      _ = 81 * Real.exp (-π * z.im) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 1
          · norm_num
          · congr 1; push_cast; ring
  have hmid : ‖2 * theta2 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4 + 5 * theta4 z ^ 8‖ ≤ 30000 := by
    have ha := norm_add_le (2 * theta2 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4) (5 * theta4 z ^ 8)
    have hb := norm_add_le (2 * theta2 z ^ 8) (5 * theta2 z ^ 4 * theta4 z ^ 4)
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at ha hb
    have p24 : ‖theta2 z‖ ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h2le 4
    have p28 : ‖theta2 z‖ ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h2le 8
    have p44 : ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h4.2 4
    have p48 : ‖theta4 z‖ ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h4.2 8
    have pmul : ‖theta2 z‖ ^ 4 * ‖theta4 z‖ ^ 4 ≤ 3 ^ 4 * 2 ^ 4 := by gcongr
    norm_num at p28 p48 pmul
    linarith
  have hden : (1 / (2 : ℝ) ^ 32) ≤ ‖theta3 z ^ 8 * theta4 z ^ 8‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have p3 : (1 / 4 : ℝ) ^ 8 ≤ ‖theta3 z‖ ^ 8 := pow_le_pow_left₀ (by norm_num) h3.1 8
    have p4 : (1 / 4 : ℝ) ^ 8 ≤ ‖theta4 z‖ ^ 8 := pow_le_pow_left₀ (by norm_num) h4.1 8
    have hmul : (1 / 4 : ℝ) ^ 8 * (1 / 4 : ℝ) ^ 8 ≤ ‖theta3 z‖ ^ 8 * ‖theta4 z‖ ^ 8 := by gcongr
    norm_num at hmul ⊢
    linarith
  unfold psiI
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 128 * ‖theta2 z ^ 4‖ *
          ‖2 * theta2 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4 + 5 * theta4 z ^ 8‖ /
          ‖theta3 z ^ 8 * theta4 z ^ 8‖
      ≤ 128 * (81 * Real.exp (-π * z.im)) * 30000 / (1 / (2 : ℝ) ^ 32) := by gcongr
    _ = (128 * 81 * 30000 * (2 : ℝ) ^ 32) * Real.exp (-π * z.im) := by ring
    _ ≤ (2 : ℝ) ^ 40 * 10000000 * Real.exp (-π * z.im) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

/-- Uniform exponential bound on `ψ_S(z)` on `{Im z ≥ 1/2}`. -/
theorem exists_bound_psiS_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiS z‖ ≤ C * Real.exp (2 * π * z.im) := by
  refine ⟨(2 : ℝ) ^ 30 * 1000000, by positivity, fun z hz => ?_⟩
  have h2g := norm_theta2_ge_of_half_le hz
  have h2l := norm_theta2_le_of_half_le hz
  have h3 := norm_theta3_bounds_of_half_le hz
  have h4 := norm_theta4_bounds_of_half_le hz
  have h2le : ‖theta2 z‖ ≤ 3 := by
    have : Real.exp (-π * z.im / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    linarith
  have hmid : ‖2 * theta4 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4 + 5 * theta2 z ^ 8‖ ≤ 50000 := by
    have ha := norm_add_le (2 * theta4 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4) (5 * theta2 z ^ 8)
    have hb := norm_add_le (2 * theta4 z ^ 8) (5 * theta2 z ^ 4 * theta4 z ^ 4)
    simp only [norm_mul, Complex.norm_ofNat, norm_pow] at ha hb
    have p24 : ‖theta2 z‖ ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h2le 4
    have p28 : ‖theta2 z‖ ^ 8 ≤ 3 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h2le 8
    have p44 : ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h4.2 4
    have p48 : ‖theta4 z‖ ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (norm_nonneg _) h4.2 8
    have pmul : ‖theta2 z‖ ^ 4 * ‖theta4 z‖ ^ 4 ≤ 3 ^ 4 * 2 ^ 4 := by gcongr
    norm_num at p28 p48 pmul
    linarith
  have hden : (1 / (2 : ℝ) ^ 16) * Real.exp (-2 * π * z.im) ≤ ‖theta2 z ^ 8 * theta3 z ^ 8‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    have p2 : Real.exp (-π * z.im / 4) ^ 8 ≤ ‖theta2 z‖ ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2g 8
    have p3 : (1 / 4 : ℝ) ^ 8 ≤ ‖theta3 z‖ ^ 8 := pow_le_pow_left₀ (by norm_num) h3.1 8
    have hmul : Real.exp (-π * z.im / 4) ^ 8 * (1 / 4 : ℝ) ^ 8 ≤
        ‖theta2 z‖ ^ 8 * ‖theta3 z‖ ^ 8 := by gcongr
    have heq : Real.exp (-π * z.im / 4) ^ 8 = Real.exp (-2 * π * z.im) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq] at hmul
    norm_num at hmul ⊢
    linarith
  have h44 : ‖theta4 z ^ 4‖ ≤ 16 := by
    rw [norm_pow]; calc ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h4.2 4
      _ = 16 := by norm_num
  unfold psiS
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
  have hpos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  calc 128 * ‖theta4 z ^ 4‖ *
          ‖2 * theta4 z ^ 8 + 5 * theta2 z ^ 4 * theta4 z ^ 4 + 5 * theta2 z ^ 8‖ /
          ‖theta2 z ^ 8 * theta3 z ^ 8‖
      ≤ 128 * 16 * 50000 / ((1 / (2 : ℝ) ^ 16) * Real.exp (-2 * π * z.im)) := by gcongr
    _ = (128 * 16 * 50000 * (2 : ℝ) ^ 16) * Real.exp (2 * π * z.im) := by
        rw [show -2 * π * z.im = -(2 * π * z.im) by ring, Real.exp_neg]
        field_simp
    _ ≤ (2 : ℝ) ^ 30 * 1000000 * Real.exp (2 * π * z.im) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

/-- Uniform boundedness of `ψ_S(z) - φ₋₄(z)` on `{Im z ≥ 1/2}` (pole cancellation). -/
theorem exists_bound_psiS_sub_phiM4_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiS z - phiM4 z‖ ≤ C := by
  refine ⟨(2 : ℝ) ^ 40 * (10 : ℝ) ^ 10, by positivity, fun z hz => ?_⟩
  have h2 := norm_theta2_le_of_half_le hz
  have h4 := norm_theta4_bounds_of_half_le hz
  have h4sub := norm_theta4_sub_one_le_of_half_le hz
  have hsum := norm_theta3_pow_four_add_theta4_pow_four_sub_two_le_of_half_le hz
  have ha_lt : Real.exp (-π * z.im) < 1 / 4 := exp_neg_pi_mul_le_of_half_le hz
  have ha_pos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have hsq : Real.exp (-π * z.im) ^ 2 = Real.exp (-2 * π * z.im) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2_4 : ‖theta2 z ^ 4‖ ≤ 81 * Real.exp (-π * z.im) := by
    rw [norm_pow]
    calc ‖theta2 z‖ ^ 4 ≤ (3 * Real.exp (-π * z.im / 4)) ^ 4 := by gcongr
      _ = 81 * Real.exp (-π * z.im) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 1
          · norm_num
          · congr 1; push_cast; ring
  have h2_8 : ‖theta2 z ^ 8‖ ≤ 81 ^ 2 * Real.exp (-2 * π * z.im) := by
    rw [show theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 by ring, norm_pow]
    calc ‖theta2 z ^ 4‖ ^ 2 ≤ (81 * Real.exp (-π * z.im)) ^ 2 := by gcongr
      _ = 81 ^ 2 * Real.exp (-2 * π * z.im) := by rw [mul_pow, hsq]
  have h2_12 : ‖theta2 z ^ 12‖ ≤ 81 ^ 3 * Real.exp (-2 * π * z.im) := by
    rw [show theta2 z ^ 12 = (theta2 z ^ 4) ^ 3 by ring, norm_pow]
    calc ‖theta2 z ^ 4‖ ^ 3 ≤ (81 * Real.exp (-π * z.im)) ^ 3 := by gcongr
      _ = 81 ^ 3 * Real.exp (-π * z.im) * Real.exp (-π * z.im) ^ 2 := by ring
      _ ≤ 81 ^ 3 * 1 * Real.exp (-π * z.im) ^ 2 := by gcongr; linarith
      _ = 81 ^ 3 * Real.exp (-2 * π * z.im) := by rw [hsq]; ring
  have h2_16 : ‖theta2 z ^ 16‖ ≤ 81 ^ 4 * Real.exp (-2 * π * z.im) := by
    rw [show theta2 z ^ 16 = (theta2 z ^ 4) ^ 4 by ring, norm_pow]
    calc ‖theta2 z ^ 4‖ ^ 4 ≤ (81 * Real.exp (-π * z.im)) ^ 4 := by gcongr
      _ = 81 ^ 4 * Real.exp (-π * z.im) ^ 2 * Real.exp (-π * z.im) ^ 2 := by ring
      _ ≤ 81 ^ 4 * 1 * Real.exp (-π * z.im) ^ 2 := by gcongr; nlinarith
      _ = 81 ^ 4 * Real.exp (-2 * π * z.im) := by rw [hsq]; ring
  have h4_pow : ∀ k : ℕ, ‖theta4 z ^ k‖ ≤ (2 : ℝ) ^ k := fun k => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h4.2 k
  have h4_4sub : ‖theta4 z ^ 4 - 1‖ ≤ 45 * Real.exp (-π * z.im) := by
    have hfac : theta4 z ^ 4 - 1 =
        (theta4 z - 1) * (theta4 z ^ 3 + theta4 z ^ 2 + theta4 z + 1) := by ring
    rw [hfac, norm_mul]
    have hsum4 : ‖theta4 z ^ 3 + theta4 z ^ 2 + theta4 z + 1‖ ≤ 15 := by
      have h1 := norm_add_le (theta4 z ^ 3 + theta4 z ^ 2 + theta4 z) 1
      have h2' := norm_add_le (theta4 z ^ 3 + theta4 z ^ 2) (theta4 z)
      have h3' := norm_add_le (theta4 z ^ 3) (theta4 z ^ 2)
      have p3 : ‖theta4 z ^ 3‖ ≤ 8 := (h4_pow 3).trans (by norm_num)
      have p2 : ‖theta4 z ^ 2‖ ≤ 4 := (h4_pow 2).trans (by norm_num)
      rw [norm_one] at h1; linarith [h4.2]
    calc ‖theta4 z - 1‖ * ‖theta4 z ^ 3 + theta4 z ^ 2 + theta4 z + 1‖
        ≤ (3 * Real.exp (-π * z.im)) * 15 := by gcongr
      _ = 45 * Real.exp (-π * z.im) := by ring
  have hT1 : ‖theta4 z ^ 16 * ((theta3 z ^ 4 + theta4 z ^ 4) / 2 - 1)‖ ≤
      (2 : ℝ) ^ 16 * 100 * Real.exp (-2 * π * z.im) := by
    rw [norm_mul, show (theta3 z ^ 4 + theta4 z ^ 4) / 2 - 1 =
      (theta3 z ^ 4 + theta4 z ^ 4 - 2) / 2 by ring, norm_div, Complex.norm_ofNat]
    have p16 := h4_pow 16
    calc ‖theta4 z ^ 16‖ * (‖theta3 z ^ 4 + theta4 z ^ 4 - 2‖ / 2)
        ≤ (2 : ℝ) ^ 16 * (200 * Real.exp (-2 * π * z.im) / 2) := by gcongr
      _ = (2 : ℝ) ^ 16 * 100 * Real.exp (-2 * π * z.im) := by ring
  have hT2 : ‖2 * theta2 z ^ 4 * theta4 z ^ 12 * (theta4 z ^ 4 - 1)‖ ≤
      2 * 81 * (2 : ℝ) ^ 12 * 45 * Real.exp (-2 * π * z.im) := by
    simp only [norm_mul, Complex.norm_ofNat]
    have p12 := h4_pow 12
    calc 2 * ‖theta2 z ^ 4‖ * ‖theta4 z ^ 12‖ * ‖theta4 z ^ 4 - 1‖
        ≤ 2 * (81 * Real.exp (-π * z.im)) * (2 : ℝ) ^ 12 * (45 * Real.exp (-π * z.im)) := by gcongr
      _ = 2 * 81 * (2 : ℝ) ^ 12 * 45 * Real.exp (-π * z.im) ^ 2 := by ring
      _ = 2 * 81 * (2 : ℝ) ^ 12 * 45 * Real.exp (-2 * π * z.im) := by rw [hsq]
  have hT3 : ‖theta2 z ^ 8 * theta4 z ^ 8 * (5 / 2 * theta4 z ^ 4 - 3)‖ ≤
      81 ^ 2 * (2 : ℝ) ^ 8 * 50 * Real.exp (-2 * π * z.im) := by
    rw [norm_mul, norm_mul]
    have p8 := h4_pow 8
    have hmid : ‖(5 / 2 : ℂ) * theta4 z ^ 4 - 3‖ ≤ 50 := by
      have h1 := norm_sub_le ((5 / 2 : ℂ) * theta4 z ^ 4) 3
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, Complex.norm_ofNat] at h1
      have p4 : ‖theta4 z ^ 4‖ ≤ 16 := (h4_pow 4).trans (by norm_num)
      linarith
    calc ‖theta2 z ^ 8‖ * ‖theta4 z ^ 8‖ * ‖(5 / 2 : ℂ) * theta4 z ^ 4 - 3‖
        ≤ (81 ^ 2 * Real.exp (-2 * π * z.im)) * (2 : ℝ) ^ 8 * 50 := by gcongr
      _ = 81 ^ 2 * (2 : ℝ) ^ 8 * 50 * Real.exp (-2 * π * z.im) := by ring
  have hT4 : ‖2 * theta2 z ^ 12 * theta4 z ^ 4‖ ≤
      2 * 81 ^ 3 * (2 : ℝ) ^ 4 * Real.exp (-2 * π * z.im) := by
    simp only [norm_mul, Complex.norm_ofNat]
    have p4 := h4_pow 4
    calc 2 * ‖theta2 z ^ 12‖ * ‖theta4 z ^ 4‖
        ≤ 2 * (81 ^ 3 * Real.exp (-2 * π * z.im)) * (2 : ℝ) ^ 4 := by gcongr
      _ = 2 * 81 ^ 3 * (2 : ℝ) ^ 4 * Real.exp (-2 * π * z.im) := by ring
  have hnum : ‖ModularForm.discriminant z * (psiS z - phiM4 z)‖ ≤
      (10 : ℝ) ^ 10 * Real.exp (-2 * π * z.im) := by
    rw [discriminant_mul_psiS_sub_phiM4]
    set a1 := theta4 z ^ 16 * ((theta3 z ^ 4 + theta4 z ^ 4) / 2 - 1)
    set a2 := 2 * theta2 z ^ 4 * theta4 z ^ 12 * (theta4 z ^ 4 - 1)
    set a3 := theta2 z ^ 8 * theta4 z ^ 8 * (5 / 2 * theta4 z ^ 4 - 3)
    set a4 := 2 * theta2 z ^ 12 * theta4 z ^ 4
    set a5 := theta2 z ^ 16
    have htri : ‖a1 + a2 + a3 - a4 - a5‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ := by
      linarith [norm_sub_le (a1 + a2 + a3 - a4) a5, norm_sub_le (a1 + a2 + a3) a4,
        norm_add_le (a1 + a2) a3, norm_add_le a1 a2]
    have hsum_le : ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ ≤
        ((2 : ℝ) ^ 16 * 100 + 2 * 81 * (2 : ℝ) ^ 12 * 45 + 81 ^ 2 * (2 : ℝ) ^ 8 * 50 +
          2 * 81 ^ 3 * (2 : ℝ) ^ 4 + 81 ^ 4) * Real.exp (-2 * π * z.im) := by
      linarith
    have hcoef : (2 : ℝ) ^ 16 * 100 + 2 * 81 * (2 : ℝ) ^ 12 * 45 + 81 ^ 2 * (2 : ℝ) ^ 8 * 50 +
        2 * 81 ^ 3 * (2 : ℝ) ^ 4 + 81 ^ 4 ≤ (10 : ℝ) ^ 10 := by norm_num
    have hq_pos : 0 ≤ Real.exp (-2 * π * z.im) := (Real.exp_pos _).le
    exact htri.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcoef hq_pos))
  have hΔ := norm_discriminant_ge_of_half_le hz
  have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  rw [← mul_div_cancel_left₀ (psiS z - phiM4 z) hΔ_ne, norm_div]
  calc ‖ModularForm.discriminant z * (psiS z - phiM4 z)‖ / ‖ModularForm.discriminant z‖
      ≤ ((10 : ℝ) ^ 10 * Real.exp (-2 * π * z.im)) /
          ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im)) := by gcongr
    _ = (2 : ℝ) ^ 40 * (10 : ℝ) ^ 10 := by field_simp

/-! ### Section 3: Analytic, Schwartz, and 8D Fourier machinery for Gaussian contour integrals -/

/-- Abbreviation for the 8-dimensional Euclidean space `ℝ⁸`. -/
abbrev E8 := EuclideanSpace ℝ (Fin 8)

end

public section

/-! #### Global holomorphic antiderivatives on the upper half-plane -/

private lemma exists_hasDerivAt_on_upperHalfPlaneSet {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet) :
    ∃ H : ℂ → ℂ, ∀ w ∈ upperHalfPlaneSet, HasDerivAt H (h w) w := by
  let H : ℂ → ℂ := fun w =>
    (∫ x : ℝ in (0 : ℝ)..w.re, h (x + I)) +
      I * (∫ y : ℝ in (1 : ℝ)..w.im, h (w.re + y * I))
  refine ⟨H, fun w₀ hw₀ => ?_⟩
  have hrect : ∀ w ∈ upperHalfPlaneSet,
      H w - H w₀ =
        (∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
          I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I)) := by
    intro w hw
    have hbox : Set.uIcc w₀.re w.re ×ℂ Set.uIcc (1 : ℝ) w₀.im ⊆ upperHalfPlaneSet := by
      intro z hz
      have hy : min (1 : ℝ) w₀.im ≤ z.im := hz.2.1
      have hmin : (0 : ℝ) < min 1 w₀.im := lt_min zero_lt_one hw₀
      exact lt_of_lt_of_le hmin hy
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
      (w₀.re + I) (w.re + w₀.im * I) (by
        have heq1 : (w₀.re + I).re = w₀.re := by simp
        have heq2 : (w₀.re + I).im = 1 := by simp
        have heq3 : (w.re + w₀.im * I).re = w.re := by simp
        have heq4 : (w.re + w₀.im * I).im = w₀.im := by simp
        rw [heq1, heq2, heq3, heq4]
        exact hh.mono hbox)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, Complex.mul_re, Complex.mul_im, mul_zero,
      sub_zero, mul_one, smul_eq_mul] at hcauchy
    have hcont_line : ∀ (a b : ℝ) (y : ℝ), 0 < y →
        IntervalIntegrable (fun x : ℝ => h (x + y * I)) volume a b := by
      intro a b y hy
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : (fun x : ℝ => (x : ℂ) + y * I) '' Set.uIcc a b ⊆ upperHalfPlaneSet := by
        rintro _ ⟨x, _, rfl⟩
        simpa [upperHalfPlaneSet] using hy
      exact (hh.continuousOn.comp (by fun_prop) (fun x hx => hsub ⟨x, hx, rfl⟩))
    have hcont_vert : ∀ (x a b : ℝ), 0 < a → 0 < b →
        IntervalIntegrable (fun y : ℝ => h (x + y * I)) volume a b := by
      intro x a b ha hb
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : (fun y : ℝ => (x : ℂ) + y * I) '' Set.uIcc a b ⊆ upperHalfPlaneSet := by
        rintro _ ⟨y, hy, rfl⟩
        have hmin : 0 < min a b := lt_min ha hb
        simpa [upperHalfPlaneSet] using lt_of_lt_of_le hmin hy.1
      exact (hh.continuousOn.comp (by fun_prop) (fun y hy => hsub ⟨y, hy, rfl⟩))
    have hx_split := intervalIntegral.integral_add_adjacent_intervals
      (hcont_line 0 w₀.re 1 zero_lt_one) (hcont_line w₀.re w.re 1 zero_lt_one)
    have hy_split := intervalIntegral.integral_add_adjacent_intervals
      (hcont_vert w.re 1 w₀.im zero_lt_one hw₀) (hcont_vert w.re w₀.im w.im hw₀ hw)
    have hsub_x : (∫ x : ℝ in (0 : ℝ)..w.re, h (x + I)) -
        (∫ x : ℝ in (0 : ℝ)..w₀.re, h (x + I)) = ∫ x : ℝ in w₀.re..w.re, h (x + I) := by
      simp only [Complex.ofReal_one, one_mul] at hx_split
      linear_combination hx_split.symm
    have hsub_y : (∫ y : ℝ in (1 : ℝ)..w.im, h (w.re + y * I)) -
        (∫ y : ℝ in (1 : ℝ)..w₀.im, h (w.re + y * I)) =
        ∫ y : ℝ in w₀.im..w.im, h (w.re + y * I) := by
      linear_combination hy_split.symm
    simp only [Complex.ofReal_one, one_mul] at hcauchy
    simp only [H]
    linear_combination hsub_x + I * hsub_y + hcauchy
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont_at : ContinuousAt h w₀ :=
    (hh.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hw₀)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at (ε / 2) (half_pos hε)
  have hw0_im : 0 < w₀.im := hw₀
  let r : ℝ := min (δ / 2) (w₀.im / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hw0_im)
  filter_upwards [Metric.ball_mem_nhds w₀ hr_pos] with w hw
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  have hw_re : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
  have hw_im : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
  have hw_mem : w ∈ upperHalfPlaneSet := by
    have : |w.im - w₀.im| < w₀.im / 2 := lt_of_le_of_lt hw_im (lt_of_lt_of_le hw (min_le_right _ _))
    have h1 := (abs_lt.mp this).1
    change 0 < w.im; linarith
  rw [hrect w hw_mem]
  have hlin : h w₀ * (w - w₀) =
      (∫ _x : ℝ in w₀.re..w.re, h w₀) + I * (∫ _y : ℝ in w₀.im..w.im, h w₀) := by
    simp only [intervalIntegral.integral_const, Complex.real_smul]
    have hzw : w - w₀ = ((w.re - w₀.re : ℝ) : ℂ) + I * ((w.im - w₀.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzw]; ring
  have hcont1 : IntervalIntegrable (fun x : ℝ => h (x + w₀.im * I)) volume w₀.re w.re := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hh.continuousOn.comp (by fun_prop) fun x _ => by simpa [upperHalfPlaneSet] using hw₀
  have hcont2 : IntervalIntegrable (fun y : ℝ => h (w.re + y * I)) volume w₀.im w.im := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hh.continuousOn.comp (by fun_prop) fun y hy => by
      have hmin : 0 < min w₀.im w.im := lt_min hw₀ hw_mem
      simpa [upperHalfPlaneSet] using lt_of_lt_of_le hmin hy.1
  have hdiff_eq :
      ((∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
          I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I))) -
        h w₀ * (w - w₀) =
      (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀)) +
        I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)) := by
    rw [hlin, intervalIntegral.integral_sub hcont1 intervalIntegrable_const,
      intervalIntegral.integral_sub hcont2 intervalIntegrable_const]
    ring
  rw [show ((∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
      I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I))) - (w - w₀) • h w₀ =
      (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀)) +
        I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)) by
    rw [smul_eq_mul, mul_comm (w - w₀)]; exact hdiff_eq]
  have hb1 : ‖∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀)‖ ≤
      (ε / 2) * |w.re - w₀.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hdist : dist ((x : ℂ) + w₀.im * I) w₀ < δ := by
      rw [Complex.dist_eq]
      have hsub : (x : ℂ) + w₀.im * I - w₀ = ((x - w₀.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have hle : |x - w₀.re| ≤ |w.re - w₀.re| := by
        rcases le_total w₀.re w.re with hle | hle
        · rw [Set.uIoc_of_le hle] at hx
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
          linarith [hx.2]
        · rw [Set.uIoc_of_ge hle] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
          linarith [hx.1]
      have hlt : ‖w - w₀‖ < δ / 2 := lt_of_lt_of_le hw (min_le_left _ _)
      linarith
    rw [← Complex.dist_eq]; exact (hδ hdist).le
  have hb2 : ‖∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)‖ ≤
      (ε / 2) * |w.im - w₀.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hdist : dist ((w.re : ℂ) + y * I) w₀ < δ := by
      rw [Complex.dist_eq]
      have hsub : (w.re : ℂ) + y * I - w₀ =
          ((w.re - w₀.re : ℝ) : ℂ) + ((y - w₀.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsub]
      have htri := norm_add_le ((w.re - w₀.re : ℝ) : ℂ) (((y - w₀.im : ℝ) : ℂ) * I)
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs] at htri
      have hle : |y - w₀.im| ≤ |w.im - w₀.im| := by
        rcases le_total w₀.im w.im with hle | hle
        · rw [Set.uIoc_of_le hle] at hy
          rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]
          linarith [hy.2]
        · rw [Set.uIoc_of_ge hle] at hy
          rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]
          linarith [hy.1]
      have hlt : ‖w - w₀‖ < δ / 2 := lt_of_lt_of_le hw (min_le_left _ _)
      linarith
    rw [← Complex.dist_eq]; exact (hδ hdist).le
  have htri := norm_add_le (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀))
    (I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)))
  rw [norm_mul, Complex.norm_I, one_mul] at htri
  nlinarith

/-! #### Gaussian derivatives and Schwartz-class parametric contour integrals on `ℝ⁸` -/

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (i : ℕ) (r : ℝ) :
    iteratedDeriv i (fun u : ℝ => cexp (c * (u : ℂ))) r = c ^ i * cexp (c * (r : ℂ)) := by
  induction i generalizing r with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul]
    · have h1 : HasDerivAt (fun u : ℝ => cexp (c * (u : ℂ))) (cexp (c * (r : ℂ)) * c) r := by
        have hlin : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul c
        exact hlin.cexp
      rw [h1.deriv]
      ring
    · exact ((Complex.ofRealCLM.differentiableAt (x := r)).const_mul c).cexp

private lemma norm_iteratedFDeriv_gaussian_E8_le (n : ℕ) :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧ ∀ (z : ℂ), 0 < z.im → ∀ (x : E8),
      ‖iteratedFDeriv ℝ n (fun y : E8 => cexp (π * I * z * (‖y‖ ^ 2 : ℂ))) x‖ ≤
        K * (1 + π * ‖z‖) ^ n * (1 + ‖x‖) ^ (d * n) * Real.exp (-π * z.im * ‖x‖ ^ 2) := by
  let q : E8 → ℝ := fun y => ‖y‖ ^ 2
  have hq : q.HasTemperateGrowth := Function.hasTemperateGrowth_norm_sq E8
  obtain ⟨d, C, hC, hq_bound⟩ := hq.norm_iteratedFDeriv_le_uniform n
  refine ⟨d, n.factorial * (1 + C) ^ n, by positivity, fun z hz x => ?_⟩
  let g : ℝ → ℂ := fun u => cexp (π * I * z * (u : ℂ))
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hcomp : (fun y : E8 => cexp (π * I * z * (‖y‖ ^ 2 : ℂ))) = g ∘ q := by
    ext y; simp [g, q]
  rw [hcomp]
  have hderiv : ‖iteratedFDeriv ℝ n (g ∘ q) x‖ ≤
      n.factorial * ((1 + π * ‖z‖) ^ n * Real.exp (-π * z.im * ‖x‖ ^ 2)) *
        ((1 + C) * (1 + ‖x‖) ^ d) ^ n := by
    apply norm_iteratedFDeriv_comp_le hg_smooth hq.1 (mod_cast le_top) x
    · intro i hin
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_const_mul,
        norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp]
      have hre : (π * I * z * (q x : ℂ)).re = -π * z.im * ‖x‖ ^ 2 := by
        have : (π * I * z * (q x : ℂ)) = ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * z) := by
          simp only [q]; push_cast; ring
        rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
      rw [hre]
      have hp : (π * ‖z‖) ^ i ≤ (1 + π * ‖z‖) ^ n := by
        have hnn : 0 ≤ π * ‖z‖ := mul_nonneg Real.pi_pos.le (norm_nonneg z)
        calc (π * ‖z‖) ^ i ≤ (1 + π * ‖z‖) ^ i :=
              pow_le_pow_left₀ hnn (by linarith) i
          _ ≤ (1 + π * ‖z‖) ^ n := pow_le_pow_right₀ (by linarith) hin
      exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    · intro i hi hin
      calc ‖iteratedFDeriv ℝ i q x‖ ≤ C * (1 + ‖x‖) ^ d := hq_bound i hin x
        _ ≤ (1 + C) * (1 + ‖x‖) ^ d := by gcongr; linarith
        _ ≤ ((1 + C) * (1 + ‖x‖) ^ d) ^ i :=
            le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
              (one_le_pow₀ (by linarith [norm_nonneg x]))) (by omega)
  calc ‖iteratedFDeriv ℝ n (g ∘ q) x‖
      ≤ n.factorial * ((1 + π * ‖z‖) ^ n * Real.exp (-π * z.im * ‖x‖ ^ 2)) *
          ((1 + C) * (1 + ‖x‖) ^ d) ^ n := hderiv
    _ = (n.factorial * (1 + C) ^ n) * (1 + π * ‖z‖) ^ n * (1 + ‖x‖) ^ (d * n) *
          Real.exp (-π * z.im * ‖x‖ ^ 2) := by
        rw [mul_pow, ← pow_mul]; ring

private lemma poly_mul_exp_neg_quad_le (m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-a * r ^ 2) ≤
      (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * a⁻¹ ^ m) := by
  have hpow : (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ (2 * m)) := by
    rcases le_total r 1 with h1 | h1
    · have : (1 + r) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      have : (1 : ℝ) ≤ 1 + r ^ (2 * m) := by linarith [pow_nonneg hr (2 * m)]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    · have h1r : 1 + r ≤ 2 * r := by linarith
      have hrm : r ^ m ≤ r ^ (2 * m) := pow_le_pow_right₀ h1 (by omega)
      calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) h1r m
        _ = (2 : ℝ) ^ m * r ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ (2 * m)) := by gcongr; linarith
  have hexp_le1 : Real.exp (-a * r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hexp_pow : r ^ (2 * m) * Real.exp (-a * r ^ 2) ≤ (m.factorial : ℝ) * a⁻¹ ^ m := by
    have hfac := Real.pow_div_factorial_le_exp (a * r ^ 2) (by positivity) m
    have hmul : (a * r ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (a * r ^ 2) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp hfac
      linarith
    have hrewrite : (a * r ^ 2) ^ m = a ^ m * r ^ (2 * m) := by
      rw [mul_pow, ← pow_mul]
    rw [hrewrite] at hmul
    have h1 : a ^ m * (r ^ (2 * m) * Real.exp (-a * r ^ 2)) ≤ m.factorial := by
      have he : Real.exp (a * r ^ 2) * Real.exp (-a * r ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc a ^ m * (r ^ (2 * m) * Real.exp (-a * r ^ 2))
          = (a ^ m * r ^ (2 * m)) * Real.exp (-a * r ^ 2) := by ring
        _ ≤ ((m.factorial : ℝ) * Real.exp (a * r ^ 2)) * Real.exp (-a * r ^ 2) := by gcongr
        _ = m.factorial := by rw [mul_assoc, he, mul_one]
    have hap : 0 < a ^ m := pow_pos ha m
    calc r ^ (2 * m) * Real.exp (-a * r ^ 2)
        = (a ^ m)⁻¹ * (a ^ m * (r ^ (2 * m) * Real.exp (-a * r ^ 2))) := by field_simp
      _ ≤ (a ^ m)⁻¹ * m.factorial := by gcongr
      _ = (m.factorial : ℝ) * a⁻¹ ^ m := by rw [inv_pow]; ring
  calc (1 + r) ^ m * Real.exp (-a * r ^ 2)
      ≤ ((2 : ℝ) ^ m * (1 + r ^ (2 * m))) * Real.exp (-a * r ^ 2) := by gcongr
    _ = (2 : ℝ) ^ m * (Real.exp (-a * r ^ 2) + r ^ (2 * m) * Real.exp (-a * r ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * a⁻¹ ^ m) := by gcongr

private lemma poly_mul_exp_neg_lin_le (m : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-lam * r) ≤
      (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * lam⁻¹ ^ m) := by
  have hpow : (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by
    rcases le_total r 1 with h1 | h1
    · have : (1 + r) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      have : (1 : ℝ) ≤ 1 + r ^ m := by linarith [pow_nonneg hr m]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    · have h1r : 1 + r ≤ 2 * r := by linarith
      calc (1 + r) ^ m ≤ (2 * r) ^ m := pow_le_pow_left₀ (by linarith) h1r m
        _ = (2 : ℝ) ^ m * r ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by gcongr; linarith
  have hexp_le1 : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pow : r ^ m * Real.exp (-lam * r) ≤ (m.factorial : ℝ) * lam⁻¹ ^ m := by
    have hfac := Real.pow_div_factorial_le_exp (lam * r) (by positivity) m
    have hmul : lam ^ m * r ^ m ≤ (m.factorial : ℝ) * Real.exp (lam * r) := by
      rw [← mul_pow]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp hfac
      linarith
    have h1 : lam ^ m * (r ^ m * Real.exp (-lam * r)) ≤ m.factorial := by
      have he : Real.exp (lam * r) * Real.exp (-lam * r) = 1 := by
        rw [← Real.exp_add]; simp
      calc lam ^ m * (r ^ m * Real.exp (-lam * r))
          = (lam ^ m * r ^ m) * Real.exp (-lam * r) := by ring
        _ ≤ ((m.factorial : ℝ) * Real.exp (lam * r)) * Real.exp (-lam * r) := by gcongr
        _ = m.factorial := by rw [mul_assoc, he, mul_one]
    have hlp : 0 < lam ^ m := pow_pos hlam m
    calc r ^ m * Real.exp (-lam * r)
        = (lam ^ m)⁻¹ * (lam ^ m * (r ^ m * Real.exp (-lam * r))) := by field_simp
      _ ≤ (lam ^ m)⁻¹ * m.factorial := by gcongr
      _ = (m.factorial : ℝ) * lam⁻¹ ^ m := by rw [inv_pow]; ring
  calc (1 + r) ^ m * Real.exp (-lam * r)
      ≤ ((2 : ℝ) ^ m * (1 + r ^ m)) * Real.exp (-lam * r) := by gcongr
    _ = (2 : ℝ) ^ m * (Real.exp (-lam * r) + r ^ m * Real.exp (-lam * r)) := by ring
    _ ≤ (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * lam⁻¹ ^ m) := by gcongr

private lemma contDiff_ofReal_norm_sq :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : E8 => ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E8).1

private lemma continuous_iteratedFDeriv_gaussian_E8 (i : ℕ) (x : E8) :
    Continuous (fun z : ℂ =>
      iteratedFDeriv ℝ i (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) := by
  let F : ℂ × E8 → ℂ := fun p => cexp (π * I * p.1 * ((‖p.2‖ ^ 2 : ℝ) : ℂ))
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × E8 => π * I * p.1) :=
      contDiff_const.mul contDiff_fst
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × E8 => ((‖p.2‖ ^ 2 : ℝ) : ℂ)) :=
      contDiff_ofReal_norm_sq.comp contDiff_snd
    exact Complex.contDiff_exp.comp (h1.mul h2)
  have heq : ∀ z : ℂ,
      iteratedFDeriv ℝ i (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x =
        (iteratedFDeriv ℝ i F (z, x)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℂ E8) := by
    intro z
    have hcomp : (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        F ∘ (fun y : E8 => (z, y)) := rfl
    rw [hcomp]
    have hshift := (ContinuousLinearMap.inr ℝ ℂ E8).iteratedFDeriv_comp_right
      (f := fun p : ℂ × E8 => F ((z, 0) + p)) (hF.comp (contDiff_const.add contDiff_id)) x (i := i)
    have htr : ∀ y : E8, F (z, y) = F ((z, 0) + ContinuousLinearMap.inr ℝ ℂ E8 y) := by
      intro y; simp
    have hfun : (F ∘ fun y : E8 => (z, y)) =
        (fun p : ℂ × E8 => F ((z, 0) + p)) ∘ ContinuousLinearMap.inr ℝ ℂ E8 := by
      ext y; exact htr y
    rw [hfun, hshift (mod_cast le_top)]
    have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) i (f := F) (z, (0 : E8))
      (ContinuousLinearMap.inr ℝ ℂ E8 x)
    simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hadd ⊢
    rw [hadd]
  simp_rw [heq]
  have hcontF : Continuous (fun z : ℂ => iteratedFDeriv ℝ i F (z, x)) :=
    (hF.continuous_iteratedFDeriv (mod_cast le_top)).comp (continuous_id.prodMk continuous_const)
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℂ E8)).continuous.comp hcontF

/-- General Schwartz-class constructor for parametric Gaussian contour integrals on `ℝ⁸`. -/
private lemma exists_schwartzMap_gaussianIntegral
    {s : Set ℝ} (hs : MeasurableSet s)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict s))
    (hγ_im : ∀ t ∈ s, 0 < (γ t).im)
    (h_unif : ∀ p q : ℕ,
      IntegrableOn (fun t => ‖h t‖ * (1 + π * ‖γ t‖) ^ p * (1 + ((γ t).im)⁻¹ ^ q)) s volume)
    (h_decay : ∃ (lam : ℝ) (w : ℝ → ℝ), 0 < lam ∧
      (∀ p : ℕ, IntegrableOn (fun t => w t * (1 + π * ‖γ t‖) ^ p) s volume) ∧
      ∀ t ∈ s, ∀ r : ℝ, 0 ≤ r →
        ‖h t‖ * Real.exp (-π * (γ t).im * r ^ 2) ≤ w t * Real.exp (-lam * r)) :
    ∃ f : 𝓢(E8, ℂ), ∀ x : E8, f x = ∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)) := by
  let F : E8 → ℂ := fun x => ∫ t in s, h t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))
  let p : E8 → ℝ → FormalMultilinearSeries ℝ E8 ℂ := fun x t i =>
    h t • iteratedFDeriv ℝ i (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x
  have hbound_exists : ∀ i : ℕ, ∃ (d : ℕ) (K : ℝ), 0 < K ∧
      ∀ t ∈ s, ∀ x : E8,
        ‖p x t i‖ ≤ K * ‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d * i) *
          Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by
    intro i
    obtain ⟨d, K, hK, hb⟩ := norm_iteratedFDeriv_gaussian_E8_le i
    refine ⟨d, K, hK, fun t ht x => ?_⟩
    simp only [p, norm_smul]
    have h1 := hb (γ t) (hγ_im t ht) x
    simp only [Complex.ofReal_pow] at h1 ⊢
    calc ‖h t‖ * ‖iteratedFDeriv ℝ i (fun y : E8 => cexp (π * I * γ t * (‖y‖ : ℂ) ^ 2)) x‖
        ≤ ‖h t‖ * (K * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d * i) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by gcongr
      _ = K * ‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ‖x‖) ^ (d * i) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by ring
  choose d K hK hpb using hbound_exists
  let bound : ℕ → ℝ → ℝ := fun i t =>
    K i * ((2 : ℝ) ^ (d i * i) * (1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i))) *
      (‖h t‖ * (1 + π * ‖γ t‖) ^ i * (1 + ((γ t).im)⁻¹ ^ (d i * i)))
  have hFT : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) F (fun x i => ∫ t in s, p x t i) Set.univ := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ (bound := bound)
    · intro x _ i _
      exact hh_meas.smul ((continuous_iteratedFDeriv_gaussian_E8 i x).comp_aestronglyMeasurable
        hγ_meas)
    · filter_upwards [ae_restrict_mem hs] with t ht x _ i _
      have h1 := hpb i t ht x
      have h2 := poly_mul_exp_neg_quad_le (d i * i)
        (mul_pos Real.pi_pos (hγ_im t ht)) (norm_nonneg x)
      have h3 : (1 + ((d i * i).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d i * i)) ≤
          (1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i)) *
            (1 + ((γ t).im)⁻¹ ^ (d i * i)) := by
        rw [mul_inv, mul_pow]
        have hpos1 : 0 ≤ ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i) := by positivity
        have hpos2 : 0 ≤ ((γ t).im)⁻¹ ^ (d i * i) :=
          pow_nonneg (inv_nonneg.mpr (hγ_im t ht).le) _
        nlinarith
      have hpref : 0 ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i := by
        have hKi := (hK i).le
        have hpi := Real.pi_pos.le
        positivity
      calc ‖p x t i‖
          ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((1 + ‖x‖) ^ (d i * i) * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) := by
            simpa [neg_mul, mul_assoc] using h1
        _ ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((2 : ℝ) ^ (d i * i) *
                (1 + ((d i * i).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d i * i))) := by
            gcongr
        _ ≤ K i * ‖h t‖ * (1 + π * ‖γ t‖) ^ i *
              ((2 : ℝ) ^ (d i * i) *
                ((1 + ((d i * i).factorial : ℝ) * π⁻¹ ^ (d i * i)) *
                  (1 + ((γ t).im)⁻¹ ^ (d i * i)))) := by gcongr
        _ = bound i t := by simp only [bound]; ring
    · intro i _
      exact (h_unif i (d i * i)).const_mul _
    · filter_upwards [ae_restrict_mem hs] with t _
      have hsm : ContDiff ℝ (⊤ : ℕ∞)
          (fun y : E8 => h t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) :=
        contDiff_const.mul (Complex.contDiff_exp.comp
          (contDiff_const.mul contDiff_ofReal_norm_sq))
      have hft := (hsm.contDiffOn (s := Set.univ)).ftaylorSeriesWithin uniqueDiffOn_univ
      refine hft.congr_series (fun i _ x _ => ?_)
      simp only [p, ftaylorSeriesWithin, iteratedFDerivWithin_univ]
      have hsmul : (fun y : E8 => h t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
          h t • (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) := rfl
      have hsm1 : ContDiffAt ℝ i
          (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x :=
        ((Complex.contDiff_exp.comp
          (contDiff_const.mul contDiff_ofReal_norm_sq)).of_le (mod_cast le_top)).contDiffAt
      rw [hsmul, iteratedFDeriv_const_smul_apply hsm1]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) F := contDiffOn_univ.mp hFT.contDiffOn
  obtain ⟨lam, w, hlam, hw_int, hw_le⟩ := h_decay
  refine ⟨⟨F, hsmooth, fun k n => ?_⟩, fun x => by
    change F x = _
    simp only [F, Complex.ofReal_pow]⟩
  have hderiv_eq : ∀ x : E8, iteratedFDeriv ℝ n F x = ∫ t in s, p x t n := fun x => by
    have h := hFT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (mod_cast le_top)
      uniqueDiffOn_univ (Set.mem_univ x)
    simpa [iteratedFDerivWithin_univ] using h.symm
  let M : ℝ := K n * ((2 : ℝ) ^ (k + d n * n) *
    (1 + ((k + d n * n).factorial : ℝ) * lam⁻¹ ^ (k + d n * n)))
  refine ⟨M * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ n, fun x => ?_⟩
  rw [hderiv_eq x]
  have hpt : ∀ t ∈ s,
      ‖x‖ ^ k * ‖p x t n‖ ≤ M * (w t * (1 + π * ‖γ t‖) ^ n) := by
    intro t ht
    have h1 := hpb n t ht x
    have h2 := hw_le t ht ‖x‖ (norm_nonneg x)
    have h3 := poly_mul_exp_neg_lin_le (k + d n * n) hlam (norm_nonneg x)
    have hxk : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    have hkn : 0 ≤ K n := (hK n).le
    calc ‖x‖ ^ k * ‖p x t n‖
        ≤ (1 + ‖x‖) ^ k * (K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n * (1 + ‖x‖) ^ (d n * n) *
            Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by gcongr
      _ = K n * (1 + π * ‖γ t‖) ^ n * (1 + ‖x‖) ^ (k + d n * n) *
            (‖h t‖ * Real.exp (-π * (γ t).im * ‖x‖ ^ 2)) := by rw [pow_add]; ring
      _ ≤ K n * (1 + π * ‖γ t‖) ^ n * (1 + ‖x‖) ^ (k + d n * n) *
            (w t * Real.exp (-lam * ‖x‖)) := by gcongr
      _ = K n * ((1 + ‖x‖) ^ (k + d n * n) * Real.exp (-lam * ‖x‖)) *
            (w t * (1 + π * ‖γ t‖) ^ n) := by ring
      _ ≤ K n * ((2 : ℝ) ^ (k + d n * n) *
            (1 + ((k + d n * n).factorial : ℝ) * lam⁻¹ ^ (k + d n * n))) *
            (w t * (1 + π * ‖γ t‖) ^ n) := by
          have hw_nn : 0 ≤ w t := by
            have h0 := hw_le t ht 0 le_rfl
            simp only [sq, mul_zero, Real.exp_zero, mul_one] at h0
            exact (norm_nonneg _).trans h0
          gcongr
      _ = M * (w t * (1 + π * ‖γ t‖) ^ n) := rfl
  have hint_norm : IntegrableOn (fun t => ‖p x t n‖) s volume := by
    refine Integrable.mono'
      ((h_unif n (d n * n)).const_mul
        (K n * ((2 : ℝ) ^ (d n * n) * (1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)))))
      (hh_meas.smul ((continuous_iteratedFDeriv_gaussian_E8 n x).comp_aestronglyMeasurable
        hγ_meas)).norm ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hpb n t ht x
    have h2 := poly_mul_exp_neg_quad_le (d n * n)
      (mul_pos Real.pi_pos (hγ_im t ht)) (norm_nonneg x)
    have h3 : (1 + ((d n * n).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d n * n)) ≤
        (1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)) *
          (1 + ((γ t).im)⁻¹ ^ (d n * n)) := by
      rw [mul_inv, mul_pow]
      have hpos1 : 0 ≤ ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n) := by positivity
      have hpos2 : 0 ≤ ((γ t).im)⁻¹ ^ (d n * n) :=
        pow_nonneg (inv_nonneg.mpr (hγ_im t ht).le) _
      nlinarith
    have hpref : 0 ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n := by
      have hKn := (hK n).le
      have hpi := Real.pi_pos.le
      positivity
    calc ‖p x t n‖
        ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n *
            ((1 + ‖x‖) ^ (d n * n) * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) := by
          simpa [neg_mul, mul_assoc] using h1
      _ ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n *
            ((2 : ℝ) ^ (d n * n) *
              (1 + ((d n * n).factorial : ℝ) * (π * (γ t).im)⁻¹ ^ (d n * n))) := by gcongr
      _ ≤ K n * ‖h t‖ * (1 + π * ‖γ t‖) ^ n *
            ((2 : ℝ) ^ (d n * n) *
              ((1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)) *
                (1 + ((γ t).im)⁻¹ ^ (d n * n)))) := by gcongr
      _ = (K n * ((2 : ℝ) ^ (d n * n) *
            (1 + ((d n * n).factorial : ℝ) * π⁻¹ ^ (d n * n)))) *
            (‖h t‖ * (1 + π * ‖γ t‖) ^ n * (1 + ((γ t).im)⁻¹ ^ (d n * n))) := by ring
  calc ‖x‖ ^ k * ‖∫ t in s, p x t n‖
      ≤ ‖x‖ ^ k * ∫ t in s, ‖p x t n‖ := by gcongr; exact norm_integral_le_integral_norm _
    _ = ∫ t in s, ‖x‖ ^ k * ‖p x t n‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t in s, M * (w t * (1 + π * ‖γ t‖) ^ n) := by
        refine setIntegral_mono_on (hint_norm.const_mul _) ((hw_int n).const_mul M) hs hpt
    _ = M * ∫ t in s, w t * (1 + π * ‖γ t‖) ^ n := integral_const_mul _ _

/-! #### 8D Gaussian Fourier transform, Fubini swap, and `s = 1 / t` substitution -/

private lemma fourier_gaussian_E8 {z : ℂ} (hz : 0 < z.im) (ξ : E8) :
    𝓕 (fun x : E8 => cexp (π * I * z * (‖x‖ ^ 2 : ℂ))) ξ =
      (z ^ 4)⁻¹ * cexp (π * I * (-1 / z) * (‖ξ‖ ^ 2 : ℂ)) := by
  have hb : 0 < (-((π : ℂ) * I * z)).re := by
    have : (-((π : ℂ) * I * z)).re = π * z.im := by
      rw [show -((π : ℂ) * I * z) = ((π : ℝ) : ℂ) * (-I * z) by ring,
        Complex.re_ofReal_mul]
      simp
    rw [this]
    exact mul_pos Real.pi_pos hz
  have h := fourier_gaussian_innerProductSpace (V := E8) hb ξ
  have hfin : Module.finrank ℝ E8 = 8 := by simp [E8]
  rw [hfin] at h
  have hfn : (fun v : E8 => cexp (-(-((π : ℂ) * I * z)) * (‖v‖ : ℂ) ^ 2)) =
      fun x : E8 => cexp (π * I * z * (‖x‖ ^ 2 : ℂ)) := by
    ext x; congr 1; ring
  rw [hfn] at h
  rw [h]
  have hzne : z ≠ 0 := by intro h0; simp [h0] at hz
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (π : ℂ) / -((π : ℂ) * I * z) = I / z := by
    field_simp
    ring_nf
    simp
  have hpow : ((π : ℂ) / -((π : ℂ) * I * z)) ^ (((8 : ℕ) : ℂ) / 2) = (z ^ 4)⁻¹ := by
    rw [hdiv, show ((8 : ℕ) : ℂ) / 2 = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, div_pow,
      Complex.I_pow_four, one_div]
  have hexp : -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / -((π : ℂ) * I * z) =
      π * I * (-1 / z) * (‖ξ‖ ^ 2 : ℂ) := by
    field_simp
    ring_nf
    simp
  rw [hpow, hexp]

private lemma fourier_gaussianIntegral_E8
    {s : Set ℝ} (hs : MeasurableSet s)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict s))
    (hγ_im : ∀ t ∈ s, 0 < (γ t).im)
    (hint : IntegrableOn (fun t => ‖h t‖ * ((γ t).im ^ 4)⁻¹) s volume) (ξ : E8) :
    𝓕 (fun x : E8 => ∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) ξ =
      ∫ t in s, h t * (γ t ^ 4)⁻¹ * cexp (π * I * (-1 / γ t) * (‖ξ‖ ^ 2 : ℂ)) := by
  rw [Real.fourier_eq]
  let K : E8 → ℝ → ℂ := fun x t =>
    Real.fourierChar (-(inner ℝ x ξ)) • (h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)))
  have hsmul : ∀ x : E8,
      Real.fourierChar (-(inner ℝ x ξ)) • (∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) =
        ∫ t in s, K x t := fun x => by
    simp only [K, Circle.smul_def, smul_eq_mul]
    exact (integral_const_mul _ _).symm
  simp_rw [hsmul]
  have hK_norm : ∀ x : E8, ∀ t : ℝ,
      ‖K x t‖ = ‖h t‖ * Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by
    intro x t
    simp only [K, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_exp]
    congr 2
    have : (π * I * γ t * (‖x‖ ^ 2 : ℂ)) = ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * γ t) := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod (volume.restrict s)) := by
    have h1 : AEStronglyMeasurable (fun p : E8 × ℝ =>
        (Real.fourierChar (-(inner ℝ p.1 ξ)) : ℂ)) (volume.prod (volume.restrict s)) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : E8 × ℝ => h p.2) (volume.prod (volume.restrict s)) :=
      hh_meas.comp_snd
    have h3 : AEStronglyMeasurable (fun p : E8 × ℝ =>
        cexp (π * I * γ p.2 * (‖p.1‖ ^ 2 : ℂ))) (volume.prod (volume.restrict s)) := by
      have hg : AEStronglyMeasurable (fun p : E8 × ℝ => γ p.2)
          (volume.prod (volume.restrict s)) := hγ_meas.comp_snd
      have hx : AEStronglyMeasurable (fun p : E8 × ℝ => (‖p.1‖ ^ 2 : ℂ))
          (volume.prod (volume.restrict s)) :=
        ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow
          2).aestronglyMeasurable
      exact Complex.continuous_exp.comp_aestronglyMeasurable ((hg.const_mul (π * I)).mul hx)
    change AEStronglyMeasurable (fun p : E8 × ℝ =>
      (Real.fourierChar (-(inner ℝ p.1 ξ)) : ℂ) *
        (h p.2 * cexp (π * I * γ p.2 * (‖p.1‖ ^ 2 : ℂ)))) (volume.prod (volume.restrict s))
    exact h1.mul (h2.mul h3)
  have hjoint : Integrable (Function.uncurry K) (volume.prod (volume.restrict s)) := by
    rw [integrable_prod_iff' hK_meas]
    constructor
    · filter_upwards [ae_restrict_mem hs] with t ht
      have hre : 0 < π * (γ t).im := mul_pos Real.pi_pos (hγ_im t ht)
      have hint_g :
          Integrable (fun x : E8 => ‖h t‖ * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) volume := by
        have hgauss := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E8)
          (b := ((π * (γ t).im : ℝ) : ℂ)) (by simpa using hre) 0 0
        have hgn : Integrable (fun x : E8 => Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) volume := by
          refine hgauss.norm.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [zero_mul, add_zero, Complex.norm_exp]
          congr 1
          have : (-((π * (γ t).im : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) =
              ((-(π * (γ t).im) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        exact hgn.const_mul ‖h t‖
      refine hint_g.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · change AEStronglyMeasurable (fun x : E8 =>
          (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) *
            (h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)))) volume
        have hc1 : Continuous (fun x : E8 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
        have hc2 : Continuous (fun x : E8 => h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)))
        exact (hc1.mul hc2).aestronglyMeasurable
      · simp only [Function.uncurry, hK_norm, neg_mul]; exact le_rfl
    · refine hint.congr ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      have hre : 0 < π * (γ t).im := mul_pos Real.pi_pos (hγ_im t ht)
      have hfin : Module.finrank ℝ E8 = 8 := by simp [E8]
      have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E8) hre
      rw [hfin] at hgauss
      have heval : ∫ x : E8, ‖K x t‖ = ‖h t‖ * ((γ t).im ^ 4)⁻¹ := by
        simp_rw [hK_norm, show ∀ x : E8, -π * (γ t).im * ‖x‖ ^ 2 = -(π * (γ t).im) * ‖x‖ ^ 2 by
          intro x; ring]
        rw [integral_const_mul, hgauss]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have him : (γ t).im ≠ 0 := (hγ_im t ht).ne'
        rw [show ((8 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 1
        field_simp
      exact heval.symm
  rw [integral_integral_swap hjoint]
  refine setIntegral_congr_fun hs fun t ht => ?_
  have h1 : (∫ x : E8, K x t) = h t * 𝓕 (fun x : E8 => cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    congr 1; ext x
    simp only [K, Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, fourier_gaussian_E8 (hγ_im t ht) ξ]
  ring

private lemma integral_Ioi_one_eq_Ioc_zero_one_inv (F : ℝ → ℂ) :
    ∫ s in Set.Ioi (1 : ℝ), F s = ∫ t in Set.Ioc (0 : ℝ) 1, (((t ^ 2)⁻¹ : ℝ) : ℂ) * F t⁻¹ := by
  have himg : Inv.inv '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
    · intro hy
      refine ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
  have hinv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) (f := fun t : ℝ => t⁻¹) (f' := fun t : ℝ => -(t ^ 2)⁻¹)
    measurableSet_Ioo
    (fun t ht => (hasDerivAt_inv ht.1.ne').hasDerivWithinAt)
    (fun _ _ _ _ hxy => inv_injective hxy) F
  rw [himg] at hinv
  rw [hinv, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos ht.1 2)), Complex.real_smul]

private lemma integral_Ioc_zero_one_eq_Ioi_one_inv (F : ℝ → ℂ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, F t = ∫ s in Set.Ioi (1 : ℝ), (((s ^ 2)⁻¹ : ℝ) : ℂ) * F s⁻¹ := by
  have h := integral_Ioi_one_eq_Ioc_zero_one_inv (fun s => (((s ^ 2)⁻¹ : ℝ) : ℂ) * F s⁻¹)
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  rw [inv_inv, inv_pow, inv_inv]
  push_cast
  field_simp

/-! #### Unit-semicircle contours and master Cauchy deformation theorem -/

private def gamma1 (α : ℝ) : ℂ := -cexp (-I * (α : ℂ))
private def gamma1' (α : ℝ) : ℂ := I * cexp (-I * (α : ℂ))
private def gamma2 (α : ℝ) : ℂ := cexp (I * (α : ℂ))
private def gamma2' (α : ℝ) : ℂ := I * cexp (I * (α : ℂ))

private lemma gamma1_eq (α : ℝ) :
    gamma1 α = ((-Real.cos α : ℝ) : ℂ) + (Real.sin α : ℂ) * I := by
  unfold gamma1
  rw [show -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  have h1 : Complex.cos ((-α : ℝ) : ℂ) = (Real.cos α : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg]
  have h2 : Complex.sin ((-α : ℝ) : ℂ) = -(Real.sin α : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Complex.ofReal_neg]
  rw [h1, h2]
  push_cast
  ring

private lemma gamma2_eq (α : ℝ) :
    gamma2 α = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
  unfold gamma2
  rw [show I * (α : ℂ) = (α : ℂ) * I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma gamma1_re (α : ℝ) : (gamma1 α).re = -Real.cos α := by
  rw [gamma1_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

private lemma gamma1_im (α : ℝ) : (gamma1 α).im = Real.sin α := by
  rw [gamma1_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  ring

private lemma gamma2_re (α : ℝ) : (gamma2 α).re = Real.cos α := by
  rw [gamma2_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

private lemma gamma2_im (α : ℝ) : (gamma2 α).im = Real.sin α := by
  rw [gamma2_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]
  ring

private lemma norm_gamma1 (α : ℝ) : ‖gamma1 α‖ = 1 := by
  unfold gamma1
  rw [norm_neg, show -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_gamma1' (α : ℝ) : ‖gamma1' α‖ = 1 := by
  unfold gamma1'
  rw [norm_mul, Complex.norm_I, one_mul,
    show -I * (α : ℂ) = ((-α : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_gamma2 (α : ℝ) : ‖gamma2 α‖ = 1 := by
  unfold gamma2
  rw [show I * (α : ℂ) = (α : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_gamma2' (α : ℝ) : ‖gamma2' α‖ = 1 := by
  unfold gamma2'
  rw [norm_mul, Complex.norm_I, one_mul, show I * (α : ℂ) = (α : ℂ) * I by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_gamma1 (α : ℝ) : HasDerivAt gamma1 (gamma1' α) α := by
  have h1 : HasDerivAt (fun t : ℝ => -I * (t : ℂ)) (-I) α := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (-I)
  have h2 := h1.cexp.neg
  change HasDerivAt (fun t : ℝ => -cexp (-I * (t : ℂ))) (gamma1' α) α
  convert h2 using 1
  unfold gamma1'; ring

private lemma hasDerivAt_gamma2 (α : ℝ) : HasDerivAt gamma2 (gamma2' α) α := by
  have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I α := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul I
  have h2 := h1.cexp
  change HasDerivAt (fun t : ℝ => cexp (I * (t : ℂ))) (gamma2' α) α
  convert h2 using 1
  unfold gamma2'; ring

private lemma gamma1_pi_div_two : gamma1 (π / 2) = I := by
  rw [gamma1_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma gamma2_pi_div_two : gamma2 (π / 2) = I := by
  rw [gamma2_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma neg_one_div_gamma1 (α : ℝ) : -1 / gamma1 α = gamma2 α := by
  unfold gamma1 gamma2
  rw [div_neg, neg_div, neg_neg, one_div, ← Complex.exp_neg]
  congr 1; ring

private lemma neg_one_div_gamma2 (α : ℝ) : -1 / gamma2 α = gamma1 α := by
  unfold gamma1 gamma2
  rw [neg_div, one_div, ← Complex.exp_neg]
  congr 2; ring

private lemma gamma1'_mul_inv_pow_four (α : ℝ) :
    gamma1' α * (gamma1 α ^ 4)⁻¹ = gamma2 α ^ 2 * gamma2' α := by
  unfold gamma1 gamma1' gamma2 gamma2'
  have h4 : (-cexp (-I * (α : ℂ))) ^ 4 = cexp (-4 * I * (α : ℂ)) := by
    rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h4, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  calc I * cexp (-I * (α : ℂ)) * cexp (-(-4 * I * (α : ℂ)))
      = I * (cexp (-I * (α : ℂ)) * cexp (4 * I * (α : ℂ))) := by ring_nf
    _ = I * cexp (3 * I * (α : ℂ)) := by rw [← Complex.exp_add]; congr 2; ring
    _ = cexp ((2 : ℕ) * (I * (α : ℂ))) * (I * cexp (I * (α : ℂ))) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma gamma2'_mul_inv_pow_four (α : ℝ) :
    gamma2' α * (gamma2 α ^ 4)⁻¹ = gamma1 α ^ 2 * gamma1' α := by
  unfold gamma1 gamma1' gamma2 gamma2'
  have h4 : cexp (I * (α : ℂ)) ^ 4 = cexp (4 * I * (α : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : (-cexp (-I * (α : ℂ))) ^ 2 = cexp (-2 * I * (α : ℂ)) := by
    rw [neg_sq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h4, h2, ← Complex.exp_neg]
  calc I * cexp (I * (α : ℂ)) * cexp (-(4 * I * (α : ℂ)))
      = I * (cexp (I * (α : ℂ)) * cexp (-(4 * I * (α : ℂ)))) := by ring
    _ = I * cexp (-3 * I * (α : ℂ)) := by rw [← Complex.exp_add]; congr 2; ring
    _ = cexp (-2 * I * (α : ℂ)) * (I * cexp (-I * (α : ℂ))) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

private lemma negConj_gamma1 (α : ℝ) : -(starRingEnd ℂ (gamma1 α)) = gamma2 α := by
  rw [gamma1_eq, gamma2_eq]
  simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private lemma conj_gamma1' (α : ℝ) : starRingEnd ℂ (gamma1' α) = -gamma2' α := by
  unfold gamma1' gamma2'
  rw [map_mul, Complex.conj_I, ← Complex.exp_conj]
  simp

private lemma gamma1_im_pos {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) : 0 < (gamma1 α).im := by
  rw [gamma1_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

private lemma gamma2_im_pos {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) : 0 < (gamma2 α).im := by
  rw [gamma2_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])

private lemma im_neg_inv_eq (z : ℂ) : (-1 / z).im = z.im / Complex.normSq z := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]

private lemma im_neg_inv_of_abs_le {u ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ π / 2)
    (hu : |u| ≤ 1 - Real.cos ε) :
    1 / 2 ≤ (-1 / ((u : ℂ) + (Real.sin ε : ℂ) * I)).im ∧
      1 / (2 * ε) ≤ (-1 / ((u : ℂ) + (Real.sin ε : ℂ) * I)).im := by
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hsin_le : Real.sin ε ≤ ε := Real.sin_le hε0.le
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε⟩
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  set z : ℂ := (u : ℂ) + (Real.sin ε : ℂ) * I
  have hzim : z.im = Real.sin ε := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hzre : z.re = u := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im]
    ring
  have hnsq : Complex.normSq z = u ^ 2 + Real.sin ε ^ 2 := by
    rw [Complex.normSq_apply, hzre, hzim]; ring
  have hu2 : u ^ 2 ≤ (1 - Real.cos ε) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hnsq_le : Complex.normSq z ≤ 2 * (1 - Real.cos ε) := by
    rw [hnsq]
    have htrig := Real.sin_sq_add_cos_sq ε
    nlinarith
  have hnsq_pos : 0 < Complex.normSq z := by
    rw [hnsq]; nlinarith [sq_nonneg u, sq_pos_of_pos hsin_pos]
  have h1c_pos : 0 < 1 - Real.cos ε := by linarith
  have hge : (1 + Real.cos ε) / (2 * Real.sin ε) ≤ (-1 / z).im := by
    rw [im_neg_inv_eq, hzim]
    have heq : Real.sin ε / (2 * (1 - Real.cos ε)) = (1 + Real.cos ε) / (2 * Real.sin ε) := by
      have htrig := Real.sin_sq_add_cos_sq ε
      field_simp
      nlinarith
    rw [← heq]
    exact div_le_div_of_nonneg_left hsin_pos.le hnsq_pos hnsq_le
  have hlow : 1 / (2 * Real.sin ε) ≤ (1 + Real.cos ε) / (2 * Real.sin ε) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have h1 : (1 / 2 : ℝ) ≤ 1 / (2 * Real.sin ε) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact h1.trans (hlow.trans hge)
  · have h2 : 1 / (2 * ε) ≤ 1 / (2 * Real.sin ε) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact h2.trans (hlow.trans hge)

private lemma im_neg_inv_gamma1_add_one {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) :
    1 / 2 ≤ (-1 / (gamma1 α + 1)).im ∧ 1 / (2 * α) ≤ (-1 / (gamma1 α + 1)).im := by
  have heq : gamma1 α + 1 = ((1 - Real.cos α : ℝ) : ℂ) + (Real.sin α : ℂ) * I := by
    rw [gamma1_eq]; push_cast; ring
  rw [heq]
  have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
  exact im_neg_inv_of_abs_le h0 hpi (by rw [abs_of_nonneg (by linarith)])

private lemma im_neg_inv_gamma2_sub_one {α : ℝ} (h0 : 0 < α) (hpi : α ≤ π / 2) :
    1 / 2 ≤ (-1 / (gamma2 α - 1)).im ∧ 1 / (2 * α) ≤ (-1 / (gamma2 α - 1)).im := by
  have heq : gamma2 α - 1 = ((Real.cos α - 1 : ℝ) : ℂ) + (Real.sin α : ℂ) * I := by
    rw [gamma2_eq]; push_cast; ring
  rw [heq]
  have hcos_le1 : Real.cos α ≤ 1 := Real.cos_le_one α
  exact im_neg_inv_of_abs_le h0 hpi (by rw [abs_of_nonpos (by linarith)]; linarith)

private lemma cexp_pi_I_sub_two (r : ℝ) :
    cexp (-π * I * (r ^ 2 : ℂ)) + cexp (π * I * (r ^ 2 : ℂ)) - 2 =
      -4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 := by
  set θ : ℂ := ((π * r ^ 2 / 2 : ℝ) : ℂ)
  have hsin : ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) =
      (cexp (-θ * I) - cexp (θ * I)) * I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
  rw [hsin]
  have hsq : -4 * (((cexp (-θ * I) - cexp (θ * I)) * I / 2) ^ 2) =
      (cexp (-θ * I) - cexp (θ * I)) ^ 2 := by
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hsq, sub_sq, pow_two (cexp (-θ * I)), pow_two (cexp (θ * I)),
    ← Complex.exp_add, ← Complex.exp_add, mul_assoc (2 : ℂ), ← Complex.exp_add]
  have h0 : -θ * I + θ * I = 0 := by ring
  have hm : -θ * I + -θ * I = -π * I * (r ^ 2 : ℂ) := by simp only [θ]; push_cast; ring
  have hp : θ * I + θ * I = π * I * (r ^ 2 : ℂ) := by simp only [θ]; push_cast; ring
  rw [h0, Complex.exp_zero, hm, hp]
  ring

private lemma tendsto_intervalIntegral_Ioc_left {b : ℝ} (hb : 0 < b) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Set.Ioc 0 b) volume) :
    Filter.Tendsto (fun ε : ℝ => ∫ t in ε..b, F t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioc 0 b, F t)) := by
  have hEq : (fun ε : ℝ => ∫ t in ε..b, F t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ => ∫ t in Set.Ioc 0 b, (Set.Ioc ε b).indicator F t) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
    rw [intervalIntegral.integral_of_le hε.2.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left hε.1.le)]
  rw [Filter.tendsto_congr' hEq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖F t‖)
    (Filter.Eventually.of_forall fun ε =>
      hF.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Filter.Eventually.of_forall fun ε =>
      Filter.Eventually.of_forall fun t => norm_indicator_le_norm_self F t)
    hF.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
  exact (Set.indicator_of_mem (show t ∈ Set.Ioc ε b from ⟨hε.2, ht.2⟩) F).symm

private lemma tendsto_intervalIntegral_Ioi_right (a : ℝ) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Set.Ioi a) volume) :
    Filter.Tendsto (fun T : ℝ => ∫ t in a..T, F t) Filter.atTop
      (nhds (∫ t in Set.Ioi a, F t)) := by
  have hEq : (fun T : ℝ => ∫ t in a..T, F t) =ᶠ[Filter.atTop]
      (fun T : ℝ => ∫ t in Set.Ioi a, (Set.Ioc a T).indicator F t) := by
    filter_upwards [Filter.eventually_ge_atTop a] with T hT
    rw [intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]
  rw [Filter.tendsto_congr' hEq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖F t‖)
    (Filter.Eventually.of_forall fun T =>
      hF.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Filter.Eventually.of_forall fun T =>
      Filter.Eventually.of_forall fun t => norm_indicator_le_norm_self F t)
    hF.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop t] with T hT
  exact (Set.indicator_of_mem (show t ∈ Set.Ioc a T from ⟨ht, hT⟩) F).symm

/-- Master finite-cutoff Cauchy contour deformation identity for any holomorphic quadruple
`(g₁, g₂, g₃, g₄)` on `upperHalfPlaneSet` satisfying the second-difference relation
`g₁ + g₂ - 2 g₃ = 2 g₄` and translations `g₁(z - 1) = g₂(z + 1) = g₃(z)`. -/
private lemma finite_contour_identity
    {g₁ g₂ g₃ g₄ : ℂ → ℂ}
    (hg₃ : DifferentiableOn ℂ g₃ upperHalfPlaneSet)
    (hrel : ∀ z ∈ upperHalfPlaneSet, g₁ z + g₂ z - 2 * g₃ z = 2 * g₄ z)
    (hshift1 : ∀ z ∈ upperHalfPlaneSet, g₁ (z - 1) = g₃ z)
    (hshift2 : ∀ z ∈ upperHalfPlaneSet, g₂ (z + 1) = g₃ z)
    (r : ℝ) {ε T : ℝ} (hε0 : 0 < ε) (hε : ε < π / 2) (hT : 1 < T) :
    (∫ α in ε..(π / 2), g₁ (gamma1 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma1 α) * gamma1' α) +
    (∫ α in ε..(π / 2), g₂ (gamma2 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma2 α) * gamma2' α) -
    2 * (∫ t in Real.sin ε..(1 : ℝ),
      g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I) +
    2 * (∫ t in (1 : ℝ)..T,
      g₄ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I) =
    (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
      (∫ t in Real.sin ε..T,
        g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ)))) +
    (∫ u in (0 : ℝ)..1,
      (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
    cexp (-π * I * (r ^ 2 : ℂ)) *
      (∫ u in (0 : ℝ)..(1 - Real.cos ε),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) +
    cexp (π * I * (r ^ 2 : ℂ)) *
      (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) := by
  let E : ℂ → ℂ := fun z => cexp (π * I * (r ^ 2 : ℂ) * z)
  let f₁ : ℂ → ℂ := fun z => g₁ z * E z
  let f₂ : ℂ → ℂ := fun z => g₂ z * E z
  let f₃ : ℂ → ℂ := fun z => g₃ z * E z
  let f₄ : ℂ → ℂ := fun z => g₄ z * E z
  have hf₃_diff : DifferentiableOn ℂ f₃ upperHalfPlaneSet :=
    hg₃.mul ((differentiable_const _).mul differentiable_id).cexp.differentiableOn
  obtain ⟨H₃, hH₃⟩ := exists_hasDerivAt_on_upperHalfPlaneSet hf₃_diff
  let H₁ : ℂ → ℂ := fun z => E (-1) * H₃ (z + 1)
  let H₂ : ℂ → ℂ := fun z => E 1 * H₃ (z - 1)
  let H₄ : ℂ → ℂ := fun z => (H₁ z + H₂ z - 2 * H₃ z) / 2
  have hg1_eq : ∀ z ∈ upperHalfPlaneSet, g₁ z = g₃ (z + 1) := fun z hz => by
    have hz1 : z + 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have h := hshift1 (z + 1) hz1
    simpa using h
  have hg2_eq : ∀ z ∈ upperHalfPlaneSet, g₂ z = g₃ (z - 1) := fun z hz => by
    have hz1 : z - 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have h := hshift2 (z - 1) hz1
    simpa using h
  have hH₁ : ∀ z ∈ upperHalfPlaneSet, HasDerivAt H₁ (f₁ z) z := by
    intro z hz
    have hz1 : z + 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have hc : HasDerivAt (fun w => H₃ (w + 1)) (f₃ (z + 1)) z := by
      have h := (hH₃ (z + 1) hz1).comp z ((hasDerivAt_id z).add_const (1 : ℂ))
      rw [mul_one] at h
      exact h
    have hm := hc.const_mul (E (-1))
    convert hm using 1
    simp only [f₁, f₃, E, hg1_eq z hz]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have hH₂ : ∀ z ∈ upperHalfPlaneSet, HasDerivAt H₂ (f₂ z) z := by
    intro z hz
    have hz1 : z - 1 ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hz
    have hc : HasDerivAt (fun w => H₃ (w - 1)) (f₃ (z - 1)) z := by
      have h := (hH₃ (z - 1) hz1).comp z ((hasDerivAt_id z).sub_const (1 : ℂ))
      rw [mul_one] at h
      exact h
    have hm := hc.const_mul (E 1)
    convert hm using 1
    simp only [f₂, f₃, E, hg2_eq z hz]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have hH₄ : ∀ z ∈ upperHalfPlaneSet, HasDerivAt H₄ (f₄ z) z := by
    intro z hz
    have hd := (((hH₁ z hz).add (hH₂ z hz)).sub ((hH₃ z hz).const_mul 2)).div_const 2
    convert hd using 1
    simp only [f₁, f₂, f₃, f₄]
    have hr := hrel z hz
    have hmul : (g₁ z + g₂ z - 2 * g₃ z) * E z = 2 * g₄ z * E z := by rw [hr]
    linear_combination -hmul / 2
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hJ₁ : ∫ α in ε..(π / 2), f₁ (gamma1 α) * gamma1' α = H₁ I - H₁ (gamma1 ε) := by
    rw [← gamma1_pi_div_two]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H₁ ∘ gamma1) (fun α hα => ?_) ?_
    · rw [Set.uIcc_of_le hε.le] at hα
      have hmem : gamma1 α ∈ upperHalfPlaneSet :=
        gamma1_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      exact ((hH₁ (gamma1 α) hmem).scomp α (hasDerivAt_gamma1 α)).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    · refine ContinuousOn.intervalIntegrable ?_
      have hg1_cont : ContinuousOn f₁ upperHalfPlaneSet := by
        refine (ContinuousOn.congr (f := fun z => g₃ (z + 1) * E z) ?_ (fun z hz => by
          simp only [f₁, hg1_eq z hz]))
        exact (hg₃.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          (fun z hz => by simpa [upperHalfPlaneSet] using hz)).mul
          ((continuous_const.mul continuous_id).cexp.continuousOn)
      have hsub : Set.MapsTo gamma1 (Set.uIcc ε (π / 2)) upperHalfPlaneSet := fun α hα => by
        rw [Set.uIcc_of_le hε.le] at hα
        exact gamma1_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      have hγ1_cont : Continuous gamma1 :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg
      have hγ1'_cont : Continuous gamma1' :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      exact (hg1_cont.comp hγ1_cont.continuousOn hsub).mul hγ1'_cont.continuousOn
  have hJ₂ : ∫ α in ε..(π / 2), f₂ (gamma2 α) * gamma2' α = H₂ I - H₂ (gamma2 ε) := by
    rw [← gamma2_pi_div_two]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H₂ ∘ gamma2) (fun α hα => ?_) ?_
    · rw [Set.uIcc_of_le hε.le] at hα
      have hmem : gamma2 α ∈ upperHalfPlaneSet :=
        gamma2_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      exact ((hH₂ (gamma2 α) hmem).scomp α (hasDerivAt_gamma2 α)).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
    · refine ContinuousOn.intervalIntegrable ?_
      have hg2_cont : ContinuousOn f₂ upperHalfPlaneSet := by
        refine (ContinuousOn.congr (f := fun z => g₃ (z - 1) * E z) ?_ (fun z hz => by
          simp only [f₂, hg2_eq z hz]))
        exact (hg₃.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
          (fun z hz => by simpa [upperHalfPlaneSet] using hz)).mul
          ((continuous_const.mul continuous_id).cexp.continuousOn)
      have hsub : Set.MapsTo gamma2 (Set.uIcc ε (π / 2)) upperHalfPlaneSet := fun α hα => by
        rw [Set.uIcc_of_le hε.le] at hα
        exact gamma2_im_pos (lt_of_lt_of_le hε0 hα.1) hα.2
      have hγ2_cont : Continuous gamma2 :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hγ2'_cont : Continuous gamma2' :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      exact (hg2_cont.comp hγ2_cont.continuousOn hsub).mul hγ2'_cont.continuousOn
  have hvert : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∀ {F H : ℂ → ℂ}, (∀ z ∈ upperHalfPlaneSet, HasDerivAt H (F z) z) →
        ContinuousOn F upperHalfPlaneSet →
        ∫ t in a..b, F (I * (t : ℂ)) * I = H (I * (b : ℂ)) - H (I * (a : ℂ)) := by
    intro a b ha hab F H hH hFcont
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => H (I * (t : ℂ)))
      (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hab] at ht
      have hmem : I * (t : ℂ) ∈ upperHalfPlaneSet := by
        simpa [upperHalfPlaneSet] using lt_of_lt_of_le ha ht.1
      have hlin : HasDerivAt (fun u : ℝ => I * (u : ℂ)) I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul I
      exact ((hH (I * (t : ℂ)) hmem).scomp t hlin).congr_deriv (by rw [smul_eq_mul, mul_comm])
    · refine ContinuousOn.intervalIntegrable ?_
      have hsub : Set.MapsTo (fun t : ℝ => I * (t : ℂ)) (Set.uIcc a b) upperHalfPlaneSet := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        simpa [upperHalfPlaneSet] using lt_of_lt_of_le ha ht.1
      exact (hFcont.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn hsub).mul
        continuousOn_const
  have hJ₃ : ∫ t in Real.sin ε..(1 : ℝ), f₃ (I * (t : ℂ)) * I =
      H₃ I - H₃ (I * (Real.sin ε : ℂ)) := by
    simpa using hvert hsin_pos hsin_le1 hH₃ hf₃_diff.continuousOn
  have hJ₃T : ∫ t in Real.sin ε..T, f₃ (I * (t : ℂ)) * I =
      H₃ (I * (T : ℂ)) - H₃ (I * (Real.sin ε : ℂ)) :=
    hvert hsin_pos (hsin_le1.trans hT.le) hH₃ hf₃_diff.continuousOn
  have hf₄_cont : ContinuousOn f₄ upperHalfPlaneSet := by
    have heq : Set.EqOn f₄ (fun z => (g₃ (z + 1) + g₃ (z - 1) - 2 * g₃ z) * E z / 2)
        upperHalfPlaneSet := fun z hz => by
      simp only [f₄]
      have hr := hrel z hz
      rw [hg1_eq z hz, hg2_eq z hz] at hr
      linear_combination -hr * E z / 2
    refine ContinuousOn.congr ?_ heq
    have hc1 : ContinuousOn (fun z => g₃ (z + 1)) upperHalfPlaneSet :=
      hg₃.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        (fun z hz => by simpa [upperHalfPlaneSet] using hz)
    have hc2 : ContinuousOn (fun z => g₃ (z - 1)) upperHalfPlaneSet :=
      hg₃.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        (fun z hz => by simpa [upperHalfPlaneSet] using hz)
    exact (((hc1.add hc2).sub (continuousOn_const.mul hg₃.continuousOn)).mul
      ((continuous_const.mul continuous_id).cexp.continuousOn)).div_const 2
  have hJ₄ : ∫ t in (1 : ℝ)..T, f₄ (I * (t : ℂ)) * I = H₄ (I * (T : ℂ)) - H₄ I := by
    simpa using hvert zero_lt_one hT.le hH₄ hf₄_cont
  have hhoriz : ∀ (a b y : ℝ), 0 < y →
      ∫ u in a..b, f₃ ((u : ℂ) + (y : ℂ) * I) =
        H₃ ((b : ℂ) + (y : ℂ) * I) - H₃ ((a : ℂ) + (y : ℂ) * I) := by
    intro a b y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => H₃ ((u : ℂ) + (y : ℂ) * I)) (fun u _ => ?_) ?_
    · have hmem : (u : ℂ) + (y : ℂ) * I ∈ upperHalfPlaneSet := by
        simpa [upperHalfPlaneSet] using hy
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((y : ℂ) * I)
      have h := (hH₃ ((u : ℂ) + (y : ℂ) * I) hmem).scomp u hlin
      rw [one_smul] at h
      exact h
    · refine ContinuousOn.intervalIntegrable ?_
      exact hf₃_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hy)
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have htop1 : ∫ u in (0 : ℝ)..1, f₃ ((u : ℂ) + (T : ℂ) * I) =
      H₃ (I * (T : ℂ) + 1) - H₃ (I * (T : ℂ)) := by
    simpa [add_comm, mul_comm] using hhoriz 0 1 T hT_pos
  have htop2 : ∫ u in (0 : ℝ)..1, f₃ ((u : ℂ) - 1 + (T : ℂ) * I) =
      H₃ (I * (T : ℂ)) - H₃ (I * (T : ℂ) - 1) := by
    have h := hhoriz (-1) 0 T hT_pos
    have hsh := intervalIntegral.integral_comp_sub_right
      (f := fun u : ℝ => f₃ ((u : ℂ) + (T : ℂ) * I)) (a := (0 : ℝ)) (b := 1) (d := 1)
    simp only [sub_self, zero_sub] at hsh
    rw [← hsh] at h
    convert h using 1
    · refine intervalIntegral.integral_congr fun u _ => ?_
      simp [sub_add_eq_add_sub]
    · simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, Complex.ofReal_one]
      congr 1 <;> ring_nf
  have hbot1 : ∫ u in (0 : ℝ)..(1 - Real.cos ε), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) =
      H₃ (gamma1 ε + 1) - H₃ (I * (Real.sin ε : ℂ)) := by
    rw [hhoriz 0 (1 - Real.cos ε) (Real.sin ε) hsin_pos]
    congr 1 <;> congr 1
    · rw [gamma1_eq]
      simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    · simp [mul_comm]
  have hbot2 : ∫ u in (-(1 - Real.cos ε))..(0 : ℝ), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) =
      H₃ (I * (Real.sin ε : ℂ)) - H₃ (gamma2 ε - 1) := by
    rw [hhoriz (-(1 - Real.cos ε)) 0 (Real.sin ε) hsin_pos]
    congr 1 <;> congr 1
    · simp [mul_comm]
    · rw [gamma2_eq]
      simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  have htop_comb : ∫ u in (0 : ℝ)..1,
      (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
      E (-1) * (H₃ (I * (T : ℂ) + 1) - H₃ (I * (T : ℂ))) +
        E 1 * (H₃ (I * (T : ℂ) - 1) - H₃ (I * (T : ℂ))) := by
    have hsplit : ∀ u : ℝ,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) =
        E (-1) * f₃ ((u : ℂ) + (T : ℂ) * I) - E 1 * f₃ ((u : ℂ) - 1 + (T : ℂ) * I) := by
      intro u
      simp only [f₃, E]
      have hE1 : cexp (π * I * (r ^ 2 : ℂ) * 1) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) - 1 + (T : ℂ) * I)) =
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hEm : cexp (π * I * (r ^ 2 : ℂ) * -1) = cexp (-π * I * (r ^ 2 : ℂ)) := by
        congr 1; ring
      rw [hEm, mul_left_comm (cexp (π * I * (r ^ 2 : ℂ) * 1)), hE1]
      ring
    simp_rw [hsplit]
    have hi1 : IntervalIntegrable (fun u : ℝ => E (-1) * f₃ ((u : ℂ) + (T : ℂ) * I)) volume 0 1 :=
      (ContinuousOn.intervalIntegrable (continuousOn_const.mul (hf₃_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT_pos))))
    have hi2 : IntervalIntegrable
        (fun u : ℝ => E 1 * f₃ ((u : ℂ) - 1 + (T : ℂ) * I)) volume 0 1 :=
      (ContinuousOn.intervalIntegrable (continuousOn_const.mul (hf₃_diff.continuousOn.comp
        ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT_pos))))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, htop1, htop2]
    ring
  have hE_sum : E (-1) + E 1 - 2 = -4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 := by
    have h1 : E (-1) = cexp (-π * I * (r ^ 2 : ℂ)) := by simp only [E]; congr 1; ring
    have h2 : E 1 = cexp (π * I * (r ^ 2 : ℂ)) := by simp only [E]; congr 1; ring
    rw [h1, h2, cexp_pi_I_sub_two]
  have hJ₃T' : I * (∫ t in Real.sin ε..T, f₃ (I * (t : ℂ))) =
      H₃ (I * (T : ℂ)) - H₃ (I * (Real.sin ε : ℂ)) := by
    rw [← hJ₃T, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  change (∫ α in ε..(π / 2), f₁ (gamma1 α) * gamma1' α) +
      (∫ α in ε..(π / 2), f₂ (gamma2 α) * gamma2' α) -
      2 * (∫ t in Real.sin ε..(1 : ℝ), f₃ (I * (t : ℂ)) * I) +
      2 * (∫ t in (1 : ℝ)..T, f₄ (I * (t : ℂ)) * I) =
      (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
        (∫ t in Real.sin ε..T, f₃ (I * (t : ℂ))) +
      (∫ u in (0 : ℝ)..1,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
      cexp (-π * I * (r ^ 2 : ℂ)) *
        (∫ u in (0 : ℝ)..(1 - Real.cos ε), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)) +
      cexp (π * I * (r ^ 2 : ℂ)) *
        (∫ u in (-(1 - Real.cos ε))..(0 : ℝ), f₃ ((u : ℂ) + (Real.sin ε : ℂ) * I))
  rw [hJ₁, hJ₂, hJ₃, hJ₄, htop_comb, hbot1, hbot2, mul_assoc, hJ₃T', ← hE_sum]
  have hEm : cexp (-π * I * (r ^ 2 : ℂ)) = E (-1) := by simp only [E]; congr 1; ring
  have hEp : cexp (π * I * (r ^ 2 : ℂ)) = E 1 := by simp only [E]; congr 1; ring
  rw [hEm, hEp]
  simp only [H₁, H₂, H₄]
  ring

/-! ### Section 4: Radial Schwartz Fourier `±1` eigenfunctions `a` and `b` on `ℝ⁸` -/

private lemma inv_pow_mul_exp_neg_inv_le (q : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    t⁻¹ ^ q * Real.exp (-c / t) ≤ (q.factorial : ℝ) * c⁻¹ ^ q := by
  have hfac := Real.pow_div_factorial_le_exp (c / t) (by positivity) q
  have hmul : (c / t) ^ q ≤ (q.factorial : ℝ) * Real.exp (c / t) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < q.factorial)).mp hfac
    linarith
  have he : Real.exp (c / t) * Real.exp (-c / t) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  have h1 : c ^ q * (t⁻¹ ^ q * Real.exp (-c / t)) ≤ q.factorial := by
    have hpow : (c / t) ^ q = c ^ q * t⁻¹ ^ q := by rw [div_eq_mul_inv, mul_pow]
    calc c ^ q * (t⁻¹ ^ q * Real.exp (-c / t))
        = (c / t) ^ q * Real.exp (-c / t) := by rw [hpow]; ring
      _ ≤ ((q.factorial : ℝ) * Real.exp (c / t)) * Real.exp (-c / t) := by gcongr
      _ = q.factorial := by rw [mul_assoc, he, mul_one]
  have hcp : 0 < c ^ q := pow_pos hc q
  calc t⁻¹ ^ q * Real.exp (-c / t)
      = (c ^ q)⁻¹ * (c ^ q * (t⁻¹ ^ q * Real.exp (-c / t))) := by field_simp
    _ ≤ (c ^ q)⁻¹ * q.factorial := by gcongr
    _ = (q.factorial : ℝ) * c⁻¹ ^ q := by rw [inv_pow]; ring

private lemma pow_mul_exp_neg_le (p : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    t ^ p * Real.exp (-c * t) ≤ (p.factorial : ℝ) * c⁻¹ ^ p := by
  have hfac := Real.pow_div_factorial_le_exp (c * t) (by positivity) p
  have hmul : (c * t) ^ p ≤ (p.factorial : ℝ) * Real.exp (c * t) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < p.factorial)).mp hfac
    linarith
  have he : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : c ^ p * (t ^ p * Real.exp (-c * t)) ≤ p.factorial := by
    calc c ^ p * (t ^ p * Real.exp (-c * t))
        = (c * t) ^ p * Real.exp (-c * t) := by rw [mul_pow]; ring
      _ ≤ ((p.factorial : ℝ) * Real.exp (c * t)) * Real.exp (-c * t) := by gcongr
      _ = p.factorial := by rw [mul_assoc, he, mul_one]
  have hcp : 0 < c ^ p := pow_pos hc p
  calc t ^ p * Real.exp (-c * t)
      = (c ^ p)⁻¹ * (c ^ p * (t ^ p * Real.exp (-c * t))) := by field_simp
    _ ≤ (c ^ p)⁻¹ * p.factorial := by gcongr
    _ = (p.factorial : ℝ) * c⁻¹ ^ p := by rw [inv_pow]; ring

private lemma am_gm_inv_add_mul_sq {a b lam t r : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hlam : lam ^ 2 ≤ a * b) : 2 * lam * r ≤ a / t + b * t * r ^ 2 := by
  have hprod : 0 ≤ a * (a + b * t ^ 2 * r ^ 2 - 2 * lam * r * t) := by
    have hid : a * (a + b * t ^ 2 * r ^ 2 - 2 * lam * r * t) =
        (a - lam * r * t) ^ 2 + (a * b - lam ^ 2) * (r * t) ^ 2 := by ring
    rw [hid]
    nlinarith [sq_nonneg (a - lam * r * t), sq_nonneg (r * t)]
  have hnum : 2 * lam * r * t ≤ a + b * t ^ 2 * r ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hnum ht.le
  have h1 : 2 * lam * r * t / t = 2 * lam * r := by field_simp
  have h2 : (a + b * t ^ 2 * r ^ 2) / t = a / t + b * t * r ^ 2 := by field_simp
  linarith

private lemma ofComplex_eq_mk_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := by
  simpa using UpperHalfPlane.ofComplex_apply_of_im_pos hz

/-- Universal constructor producing a radial real Schwartz Fourier `σ`-eigenfunction on `ℝ⁸`
(`σ = ±1`) from a quadruple of upper-half-plane kernels `(g₁, g₂, g₃, g₄)`. -/
private lemma exists_schwartz_contour_eigenfunc
    {g₁ g₂ g₃ g₄ : ℂ → ℂ}
    (hc1 : ContinuousOn g₁ upperHalfPlaneSet)
    (hc2 : ContinuousOn g₂ upperHalfPlaneSet)
    (hc3 : ContinuousOn g₃ upperHalfPlaneSet)
    (hc4 : ContinuousOn g₄ upperHalfPlaneSet)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hb1 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₁ (gamma1 α)‖ ≤ C * Real.exp (-c / α))
    (hb2 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₂ (gamma2 α)‖ ≤ C * Real.exp (-c / α))
    (hb3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g₃ (I * (t : ℂ))‖ ≤ C * Real.exp (-c / t))
    (hb4 : ∀ t ∈ Set.Ioi (1 : ℝ), ‖g₄ (I * (t : ℂ))‖ ≤ C * Real.exp (-c * t))
    (hconj12 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2),
      g₂ (gamma2 α) = starRingEnd ℂ (g₁ (gamma1 α)))
    (him3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (g₃ (I * (t : ℂ))).im = 0)
    (him4 : ∀ t ∈ Set.Ioi (1 : ℝ), (g₄ (I * (t : ℂ))).im = 0)
    {σ : ℝ}
    (hS1 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2),
      gamma2 α ^ 2 * g₁ (gamma1 α) = (σ : ℂ) * g₂ (gamma2 α))
    (hS2 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2),
      gamma1 α ^ 2 * g₂ (gamma2 α) = (σ : ℂ) * g₁ (gamma1 α))
    (hS3 : ∀ s ∈ Set.Ioi (1 : ℝ),
      (s : ℂ) ^ 2 * g₃ (I * (s⁻¹ : ℂ)) = -(σ : ℂ) * g₄ (I * (s : ℂ)))
    (hS4 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (t : ℂ) ^ 2 * g₄ (I * (t⁻¹ : ℂ)) = -(σ : ℂ) * g₃ (I * (t : ℂ))) :
    ∃ f : 𝓢(E8, ℝ),
      (∀ x : E8, (f x : ℂ) =
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in Set.Ioi (1 : ℝ),
                (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) ∧
      (∀ x y : E8, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ ξ : E8, 𝓕 (fun x : E8 => (f x : ℂ)) ξ = (σ : ℂ) * (f ξ : ℂ)) := by
  have hγ1_cont : Continuous gamma1 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg
  have hγ1'_cont : Continuous gamma1' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hγ2_cont : Continuous gamma2 :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hγ2'_cont : Continuous gamma2' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hIt_cont : Continuous (fun t : ℝ => I * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hsin_ge : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), (2 / π) * α ≤ Real.sin α := fun α hα =>
    Real.mul_le_sin hα.1.le hα.2
  have h_arc_schwartz :
      ∀ (g γ γ' : ℝ → ℂ),
        ContinuousOn g (Set.Ioc (0 : ℝ) (π / 2)) →
        Continuous γ → Continuous γ' →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖γ α‖ = 1) →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖γ' α‖ = 1) →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), (γ α).im = Real.sin α) →
        (∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g α‖ ≤ C * Real.exp (-c / α)) →
        ∃ f : 𝓢(E8, ℂ), ∀ x : E8,
          f x = ∫ α in Set.Ioc (0 : ℝ) (π / 2),
            g α * γ' α * cexp (π * I * γ α * (‖x‖ ^ 2 : ℂ)) := by
    intro g γ γ' hg_cont hγc hγ'c hγn hγ'n hγim hgb
    refine exists_schwartzMap_gaussianIntegral measurableSet_Ioc
      ((hg_cont.mul hγ'c.continuousOn).aestronglyMeasurable measurableSet_Ioc)
      hγc.aestronglyMeasurable
      (fun α hα => by
        rw [hγim α hα]
        exact Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2]))
      ?_ ?_
    · intro p q
      let M : ℝ := C * (1 + π) ^ p * (1 + (π / 2) ^ q * ((q.factorial : ℝ) * c⁻¹ ^ q))
      have hmeas : AEStronglyMeasurable (fun α : ℝ =>
          ‖g α * γ' α‖ * (1 + π * ‖γ α‖) ^ p * (1 + ((γ α).im)⁻¹ ^ q))
          (volume.restrict (Set.Ioc (0 : ℝ) (π / 2))) := by
        have hm1 : AEStronglyMeasurable (fun α : ℝ => g α * γ' α)
            (volume.restrict (Set.Ioc (0 : ℝ) (π / 2))) :=
          (hg_cont.mul hγ'c.continuousOn).aestronglyMeasurable measurableSet_Ioc
        have hm2 : Continuous (fun α : ℝ => (1 + π * ‖γ α‖) ^ p) := by fun_prop
        have hm3 : ContinuousOn (fun α : ℝ => 1 + ((γ α).im)⁻¹ ^ q) (Set.Ioc 0 (π / 2)) := by
          refine continuousOn_const.add (ContinuousOn.pow ?_ q)
          exact (Complex.continuous_im.comp hγc).continuousOn.inv₀ (fun α hα => by
            change (γ α).im ≠ 0
            rw [hγim α hα]
            exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne')
        exact (hm1.norm.mul hm2.aestronglyMeasurable).mul
          (hm3.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
      have hα_pos : 0 < α := hα.1
      have hsin_pos : 0 < Real.sin α :=
        Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      have hinv_le : (Real.sin α)⁻¹ ≤ (π / 2) * α⁻¹ := by
        have h1 := hsin_ge α hα
        rw [inv_le_comm₀ hsin_pos (by positivity)]
        calc ((π / 2) * α⁻¹)⁻¹ = (2 / π) * α := by field_simp
          _ ≤ Real.sin α := h1
      have hinv_pow : (Real.sin α)⁻¹ ^ q ≤ (π / 2) ^ q * α⁻¹ ^ q := by
        calc (Real.sin α)⁻¹ ^ q ≤ ((π / 2) * α⁻¹) ^ q :=
              pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv_le q
          _ = (π / 2) ^ q * α⁻¹ ^ q := mul_pow _ _ _
      have hexp_le1 : Real.exp (-c / α) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα_pos).le)
      have hq_le := inv_pow_mul_exp_neg_inv_le q hc hα_pos
      rw [hγim α hα, Real.norm_of_nonneg (by positivity), norm_mul, hγ'n α hα, mul_one,
        hγn α hα, mul_one]
      have hpi_nn : (0 : ℝ) ≤ (1 + π) ^ p := by positivity
      calc ‖g α‖ * (1 + π) ^ p * (1 + (Real.sin α)⁻¹ ^ q)
          ≤ (C * Real.exp (-c / α)) * (1 + π) ^ p * (1 + (π / 2) ^ q * α⁻¹ ^ q) := by
            have := hgb α hα; gcongr
        _ = C * (1 + π) ^ p *
              (Real.exp (-c / α) + (π / 2) ^ q * (α⁻¹ ^ q * Real.exp (-c / α))) := by
            ring
        _ ≤ C * (1 + π) ^ p * (1 + (π / 2) ^ q * ((q.factorial : ℝ) * c⁻¹ ^ q)) := by gcongr
    · let lam : ℝ := min c 1
      have hlam : 0 < lam := lt_min hc zero_lt_one
      refine ⟨2 * lam, fun _ => C, by positivity, fun p => ?_, fun α hα r hr => ?_⟩
      · have hcon : IntegrableOn (fun _ : ℝ => C * (1 + π) ^ p) (Set.Ioc 0 (π / 2)) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        refine hcon.congr_fun (fun α hα => ?_) measurableSet_Ioc
        rw [hγn α hα, mul_one]
      · rw [norm_mul, hγ'n α hα, mul_one, hγim α hα]
        have h1 := hgb α hα
        have hsin_mul : 2 * α * r ^ 2 ≤ π * Real.sin α * r ^ 2 := by
          have hs := hsin_ge α hα
          have h2 : 2 * α ≤ π * Real.sin α := by
            have := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
            have hpi : π * ((2 / π) * α) = 2 * α := by field_simp
            linarith
          nlinarith [sq_nonneg r]
        have hlam2 : lam ^ 2 ≤ c * 2 := by
          have h1' : lam ≤ c := min_le_left _ _
          have h2' : lam ≤ 1 := min_le_right _ _
          nlinarith
        have ham := am_gm_inv_add_mul_sq (a := c) (b := 2) (lam := lam) (t := α) (r := r)
          hc hα.1 hlam2
        calc ‖g α‖ * Real.exp (-π * Real.sin α * r ^ 2)
            ≤ (C * Real.exp (-c / α)) * Real.exp (-π * Real.sin α * r ^ 2) := by gcongr
          _ = C * Real.exp (-(c / α + π * Real.sin α * r ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (-(2 * lam) * r) := by
              gcongr; linarith
  have h1_cont : ContinuousOn (fun α => g₁ (gamma1 α)) (Set.Ioc (0 : ℝ) (π / 2)) :=
    hc1.comp hγ1_cont.continuousOn (fun α hα => gamma1_im_pos hα.1 hα.2)
  have h2_cont : ContinuousOn (fun α => g₂ (gamma2 α)) (Set.Ioc (0 : ℝ) (π / 2)) :=
    hc2.comp hγ2_cont.continuousOn (fun α hα => gamma2_im_pos hα.1 hα.2)
  obtain ⟨f₁, hf₁⟩ := h_arc_schwartz (fun α => g₁ (gamma1 α)) gamma1 gamma1' h1_cont hγ1_cont
    hγ1'_cont (fun α _ => norm_gamma1 α) (fun α _ => norm_gamma1' α) (fun α _ => gamma1_im α) hb1
  obtain ⟨f₂, hf₂⟩ := h_arc_schwartz (fun α => g₂ (gamma2 α)) gamma2 gamma2' h2_cont hγ2_cont
    hγ2'_cont (fun α _ => norm_gamma2 α) (fun α _ => norm_gamma2' α) (fun α _ => gamma2_im α) hb2
  have h3_cont : ContinuousOn (fun t : ℝ => g₃ (I * (t : ℂ)) * I) (Set.Ioc (0 : ℝ) 1) :=
    (hc3.comp hIt_cont.continuousOn (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
      continuousOn_const
  obtain ⟨f₃, hf₃⟩ : ∃ f : 𝓢(E8, ℂ), ∀ x : E8,
      f x = ∫ t in Set.Ioc (0 : ℝ) 1,
        (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := by
    refine exists_schwartzMap_gaussianIntegral measurableSet_Ioc
      (h3_cont.aestronglyMeasurable measurableSet_Ioc)
      hIt_cont.aestronglyMeasurable
      (fun t ht => by simpa using ht.1) ?_ ?_
    · intro p q
      let M : ℝ := C * (1 + π) ^ p * (1 + (q.factorial : ℝ) * c⁻¹ ^ q)
      have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          ‖g₃ (I * (t : ℂ)) * I‖ * (1 + π * ‖I * (t : ℂ)‖) ^ p * (1 + ((I * (t : ℂ)).im)⁻¹ ^ q))
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        have hm1 : AEStronglyMeasurable (fun t : ℝ => g₃ (I * (t : ℂ)) * I)
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          h3_cont.aestronglyMeasurable measurableSet_Ioc
        have hm2 : Continuous (fun t : ℝ => (1 + π * ‖I * (t : ℂ)‖) ^ p) := by fun_prop
        have hm3 : ContinuousOn (fun t : ℝ => 1 + ((I * (t : ℂ)).im)⁻¹ ^ q) (Set.Ioc 0 1) := by
          refine continuousOn_const.add (ContinuousOn.pow ?_ q)
          exact ((Complex.continuous_im.comp hIt_cont).continuousOn.inv₀
            (fun t ht => by simpa using ht.1.ne'))
        exact (hm1.norm.mul hm2.aestronglyMeasurable).mul
          (hm3.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := ht.1
      have hnt : ‖I * (t : ℂ)‖ = t := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have himt : (I * (t : ℂ)).im = t := by simp
      have hexp_le1 : Real.exp (-c / t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc ht_pos).le)
      have hq_le := inv_pow_mul_exp_neg_inv_le q hc ht_pos
      rw [hnt, himt, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I, mul_one]
      have h1 : 1 + π * t ≤ 1 + π := by nlinarith [Real.pi_pos, ht.2]
      have h1nn : 0 ≤ 1 + π * t := by positivity
      calc ‖g₃ (I * (t : ℂ))‖ * (1 + π * t) ^ p * (1 + t⁻¹ ^ q)
          ≤ (C * Real.exp (-c / t)) * (1 + π) ^ p * (1 + t⁻¹ ^ q) := by
            have := hb3 t ht; gcongr
        _ = C * (1 + π) ^ p * (Real.exp (-c / t) + t⁻¹ ^ q * Real.exp (-c / t)) := by ring
        _ ≤ C * (1 + π) ^ p * (1 + (q.factorial : ℝ) * c⁻¹ ^ q) := by gcongr
    · let lam : ℝ := min c 1
      have hlam : 0 < lam := lt_min hc zero_lt_one
      refine ⟨2 * lam, fun _ => C, by positivity, fun p => ?_, fun t ht r hr => ?_⟩
      · have hcon : IntegrableOn (fun _ : ℝ => C * (1 + π) ^ p) (Set.Ioc 0 1) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hmeas : AEStronglyMeasurable (fun t : ℝ => C * (1 + π * ‖I * (t : ℂ)‖) ^ p)
            (volume.restrict (Set.Ioc 0 1)) := by
          have : Continuous (fun t : ℝ => C * (1 + π * ‖I * (t : ℂ)‖) ^ p) := by fun_prop
          exact this.aestronglyMeasurable
        refine hcon.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := ht.1
        have hnt : ‖I * (t : ℂ)‖ = t := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        rw [hnt, Real.norm_of_nonneg (by positivity)]
        have h1 : 1 + π * t ≤ 1 + π := by nlinarith [Real.pi_pos, ht.2]
        have h1nn : 0 ≤ 1 + π * t := by positivity
        gcongr
      · rw [norm_mul, Complex.norm_I, mul_one, show (I * (t : ℂ)).im = t by simp]
        have hlam2 : lam ^ 2 ≤ c * π := by
          have h1' : lam ≤ c := min_le_left _ _
          have h2' : lam ≤ 1 := min_le_right _ _
          have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
          nlinarith
        have ham := am_gm_inv_add_mul_sq (a := c) (b := π) (lam := lam) (t := t) (r := r)
          hc ht.1 hlam2
        calc ‖g₃ (I * (t : ℂ))‖ * Real.exp (-π * t * r ^ 2)
            ≤ (C * Real.exp (-c / t)) * Real.exp (-π * t * r ^ 2) := by
              have := hb3 t ht; gcongr
          _ = C * Real.exp (-(c / t + π * t * r ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ C * Real.exp (-(2 * lam) * r) := by gcongr; linarith
  have h4_cont : ContinuousOn (fun t : ℝ => g₄ (I * (t : ℂ)) * I) (Set.Ioi (1 : ℝ)) :=
    (hc4.comp hIt_cont.continuousOn
      (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul continuousOn_const
  obtain ⟨f₄, hf₄⟩ : ∃ f : 𝓢(E8, ℂ), ∀ x : E8,
      f x = ∫ t in Set.Ioi (1 : ℝ),
        (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := by
    have hpow_exp_int : ∀ (K : ℝ) (p : ℕ), 0 < K →
        IntegrableOn (fun t : ℝ => K * Real.exp (-c * t) * (1 + π * t) ^ p)
          (Set.Ioi (1 : ℝ)) volume := by
      intro K p hK
      let M : ℝ := K * (1 + π) ^ p * ((p.factorial : ℝ) * (c / 2)⁻¹ ^ p)
      have hdom : IntegrableOn (fun t : ℝ => M * Real.exp (-(c / 2) * t)) (Set.Ioi 1) volume :=
        (integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 1).const_mul M
      have hmeas : AEStronglyMeasurable (fun t : ℝ => K * Real.exp (-c * t) * (1 + π * t) ^ p)
          (volume.restrict (Set.Ioi 1)) := by
        have : Continuous (fun t : ℝ => K * Real.exp (-c * t) * (1 + π * t) ^ p) := by fun_prop
        exact this.aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : 1 + π * t ≤ (1 + π) * t := by nlinarith [Real.pi_pos]
      have hp : (1 + π * t) ^ p ≤ (1 + π) ^ p * t ^ p := by
        calc (1 + π * t) ^ p ≤ ((1 + π) * t) ^ p :=
              pow_le_pow_left₀ (by positivity) h1 p
          _ = (1 + π) ^ p * t ^ p := mul_pow _ _ _
      have hsplit : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpe := pow_mul_exp_neg_le p (half_pos hc) (by linarith : 0 ≤ t)
      calc K * Real.exp (-c * t) * (1 + π * t) ^ p
          ≤ K * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t)) * ((1 + π) ^ p * t ^ p) := by
            rw [hsplit]; gcongr
        _ = K * (1 + π) ^ p * (t ^ p * Real.exp (-(c / 2) * t)) * Real.exp (-(c / 2) * t) := by
            ring
        _ ≤ K * (1 + π) ^ p * ((p.factorial : ℝ) * (c / 2)⁻¹ ^ p) * Real.exp (-(c / 2) * t) := by
            gcongr
        _ = M * Real.exp (-(c / 2) * t) := rfl
    refine exists_schwartzMap_gaussianIntegral measurableSet_Ioi
      (h4_cont.aestronglyMeasurable measurableSet_Ioi)
      hIt_cont.aestronglyMeasurable
      (fun t ht => by simpa using zero_lt_one.trans ht) ?_ ?_
    · intro p q
      have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          ‖g₄ (I * (t : ℂ)) * I‖ * (1 + π * ‖I * (t : ℂ)‖) ^ p * (1 + ((I * (t : ℂ)).im)⁻¹ ^ q))
          (volume.restrict (Set.Ioi 1)) := by
        have hm1 : AEStronglyMeasurable (fun t : ℝ => g₄ (I * (t : ℂ)) * I)
            (volume.restrict (Set.Ioi 1)) :=
          h4_cont.aestronglyMeasurable measurableSet_Ioi
        have hm2 : Continuous (fun t : ℝ => (1 + π * ‖I * (t : ℂ)‖) ^ p) := by fun_prop
        have hm3 : ContinuousOn (fun t : ℝ => 1 + ((I * (t : ℂ)).im)⁻¹ ^ q) (Set.Ioi 1) := by
          refine continuousOn_const.add (ContinuousOn.pow ?_ q)
          exact ((Complex.continuous_im.comp hIt_cont).continuousOn.inv₀
            (fun t ht => by simpa using (zero_lt_one.trans ht).ne'))
        exact (hm1.norm.mul hm2.aestronglyMeasurable).mul
          (hm3.aestronglyMeasurable measurableSet_Ioi)
      refine (hpow_exp_int (2 * C) p (by positivity)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have hnt : ‖I * (t : ℂ)‖ = t := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have himt : (I * (t : ℂ)).im = t := by simp
      have hinv1 : t⁻¹ ^ q ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht1.le)
      rw [hnt, himt, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I, mul_one]
      have hgb := hb4 t ht
      have hfac : 0 ≤ (1 + π * t) ^ p := by positivity
      calc ‖g₄ (I * (t : ℂ))‖ * (1 + π * t) ^ p * (1 + t⁻¹ ^ q)
          ≤ (C * Real.exp (-c * t)) * (1 + π * t) ^ p * 2 := by
            have : 1 + t⁻¹ ^ q ≤ 2 := by linarith
            gcongr
        _ = 2 * C * Real.exp (-c * t) * (1 + π * t) ^ p := by ring
    · refine ⟨2, fun t => C * Real.exp 1 * Real.exp (-c * t), by positivity, fun p => ?_,
        fun t ht r hr => ?_⟩
      · have hdom := hpow_exp_int (C * Real.exp 1) p (by positivity)
        refine hdom.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have hnt : ‖I * (t : ℂ)‖ = t := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (zero_lt_one.trans ht).le]
        rw [hnt]
      · have ht1 : (1 : ℝ) < t := ht
        rw [norm_mul, Complex.norm_I, mul_one, show (I * (t : ℂ)).im = t by simp]
        have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
        have hpit : (1 : ℝ) ≤ π * t := by nlinarith
        have hquad : 2 * r - 1 ≤ π * t * r ^ 2 := by
          nlinarith [sq_nonneg (r - 1), sq_nonneg r]
        calc ‖g₄ (I * (t : ℂ))‖ * Real.exp (-π * t * r ^ 2)
            ≤ (C * Real.exp (-c * t)) * Real.exp (1 - 2 * r) := by
              have := hb4 t ht; gcongr; linarith
          _ = C * Real.exp 1 * Real.exp (-c * t) * Real.exp (-2 * r) := by
              rw [show (1 : ℝ) - 2 * r = 1 + (-2 * r) by ring, Real.exp_add]; ring
  let F_ℂ : 𝓢(E8, ℂ) := I • (f₁ + f₂ - (2 : ℂ) • f₃ + (2 : ℂ) • f₄)
  have hF_apply : ∀ x : E8, F_ℂ x =
      I * (f₁ x + f₂ x - 2 * f₃ x + 2 * f₄ x) := fun x => by
    simp only [F_ℂ, smul_apply, add_apply, sub_apply, smul_eq_mul]
  have hF_im : ∀ x : E8, (F_ℂ x).im = 0 := by
    intro x
    rw [hF_apply, Complex.I_mul_im]
    have hre_add : (f₁ x + f₂ x).re = 0 := by
      have hi1 : IntegrableOn (fun α : ℝ =>
          g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioc 0 (π / 2)) volume := by
        refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
          (((h1_cont.mul hγ1'_cont.continuousOn).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hγ1_cont).mul
                continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        rw [norm_mul, norm_mul, norm_gamma1', mul_one, Complex.norm_exp]
        have hre_e : (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)).re = -π * Real.sin α * ‖x‖ ^ 2 := by
          have : π * I * gamma1 α * (‖x‖ ^ 2 : ℂ) =
              ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * gamma1 α) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma1_im]; ring
        rw [hre_e]
        have h1 : Real.exp (-c / α) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
        have h2 : Real.exp (-π * Real.sin α * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
          have hnn : 0 ≤ π * Real.sin α * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₁ (gamma1 α)‖ * Real.exp (-π * Real.sin α * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c / α)) * 1 :=
              mul_le_mul (hb1 α hα) h2 (Real.exp_pos _).le (by positivity)
          _ ≤ C * 1 := by nlinarith
          _ = C := mul_one C
      have hi2 : IntegrableOn (fun α : ℝ =>
          g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioc 0 (π / 2)) volume := by
        refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
          (((h2_cont.mul hγ2'_cont.continuousOn).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hγ2_cont).mul
                continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        rw [norm_mul, norm_mul, norm_gamma2', mul_one, Complex.norm_exp]
        have hre_e : (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ)).re = -π * Real.sin α * ‖x‖ ^ 2 := by
          have : π * I * gamma2 α * (‖x‖ ^ 2 : ℂ) =
              ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * gamma2 α) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma2_im]; ring
        rw [hre_e]
        have h1 : Real.exp (-c / α) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
        have h2 : Real.exp (-π * Real.sin α * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
          have hnn : 0 ≤ π * Real.sin α * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₂ (gamma2 α)‖ * Real.exp (-π * Real.sin α * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c / α)) * 1 :=
              mul_le_mul (hb2 α hα) h2 (Real.exp_pos _).le (by positivity)
          _ ≤ C * 1 := by nlinarith
          _ = C := mul_one C
      rw [Complex.add_re, hf₁, hf₂]
      have hr1 := Complex.reCLM.integral_comp_comm hi1
      have hr2 := Complex.reCLM.integral_comp_comm hi2
      change Complex.reCLM _ + Complex.reCLM _ = 0
      rw [← hr1, ← hr2, ← integral_add (Complex.reCLM.integrable_comp hi1)
        (Complex.reCLM.integrable_comp hi2)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun α hα => ?_
      change (g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))).re +
        (g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))).re = 0
      have hstar : starRingEnd ℂ
          (g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) =
          -(g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) := by
        rw [map_mul, map_mul, ← hconj12 α hα, conj_gamma1', ← Complex.exp_conj]
        have hexp : starRingEnd ℂ (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)) =
            π * I * gamma2 α * (‖x‖ ^ 2 : ℂ) := by
          rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_pow,
            Complex.conj_ofReal]
          have hg := negConj_gamma1 α
          linear_combination (π * I * (‖x‖ : ℂ) ^ 2) * hg
        rw [hexp]
        ring
      have hre_eq := congrArg Complex.re hstar
      simp only [Complex.conj_re, Complex.neg_re] at hre_eq
      linarith
    have hre3 : (f₃ x).re = 0 := by
      have hi3 : IntegrableOn (fun t : ℝ =>
          (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioc 0 1) volume := by
        refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
          ((h3_cont.mul (Complex.continuous_exp.comp
            ((continuous_const.mul hIt_cont).mul
              continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
        have hre_e : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * t * ‖x‖ ^ 2 := by
          have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) =
              ((-π * t * ‖x‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre_e]
        have h1 : Real.exp (-c / t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc ht.1).le)
        have h2 : Real.exp (-π * t * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have ht_pos : 0 < t := ht.1
          have hnn : 0 ≤ π * t * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₃ (I * (t : ℂ))‖ * Real.exp (-π * t * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c / t)) * 1 :=
              mul_le_mul (hb3 t ht) h2 (Real.exp_pos _).le (by positivity)
          _ ≤ C * 1 := by nlinarith
          _ = C := mul_one C
      rw [hf₃]
      change Complex.reCLM _ = 0
      rw [← Complex.reCLM.integral_comp_comm hi3]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      change ((g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re = 0
      have hexp : cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) =
          ((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hexp, mul_comm _ (((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ)), Complex.re_ofReal_mul,
        Complex.mul_I_re, him3 t ht, neg_zero, mul_zero]
    have hre4 : (f₄ x).re = 0 := by
      have hi4 : IntegrableOn (fun t : ℝ =>
          (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
          (Set.Ioi 1) volume := by
        refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 1).const_mul C).mono'
          ((h4_cont.mul (Complex.continuous_exp.comp
            ((continuous_const.mul hIt_cont).mul
              continuous_const)).continuousOn).aestronglyMeasurable
            measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
        have hre_e : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * t * ‖x‖ ^ 2 := by
          have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) =
              ((-π * t * ‖x‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre_e]
        have h2 : Real.exp (-π * t * ‖x‖ ^ 2) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have ht_pos : 0 < t := zero_lt_one.trans ht
          have hnn : 0 ≤ π * t * ‖x‖ ^ 2 := by positivity
          linarith
        calc ‖g₄ (I * (t : ℂ))‖ * Real.exp (-π * t * ‖x‖ ^ 2)
            ≤ (C * Real.exp (-c * t)) * 1 := by have := hb4 t ht; gcongr
          _ = C * Real.exp (-c * t) := mul_one _
      rw [hf₄]
      change Complex.reCLM _ = 0
      rw [← Complex.reCLM.integral_comp_comm hi4]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      change ((g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re = 0
      have hexp : cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) =
          ((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hexp, mul_comm _ (((Real.exp (-π * t * ‖x‖ ^ 2) : ℝ) : ℂ)), Complex.re_ofReal_mul,
        Complex.mul_I_re, him4 t ht, neg_zero, mul_zero]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
    rw [show (f₁ x).re + (f₂ x).re = (f₁ x + f₂ x).re from (Complex.add_re _ _).symm, hre_add,
      hre3, hre4]
    ring
  let f : 𝓢(E8, ℝ) := SchwartzMap.postcompCLM Complex.reCLM F_ℂ
  have hf_coe : ∀ x : E8, (f x : ℂ) = F_ℂ x := fun x => by
    apply Complex.ext
    · simp [f, SchwartzMap.postcompCLM_apply]
    · simp [hF_im x]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    rw [hf_coe, hF_apply, hf₁, hf₂, hf₃, hf₄]
  · intro x y hxy
    have h1 : (f x : ℂ) = (f y : ℂ) := by
      rw [hf_coe, hf_coe, hF_apply, hF_apply, hf₁, hf₁, hf₂, hf₂, hf₃, hf₃, hf₄, hf₄, hxy]
    exact Complex.ofReal_injective h1
  · intro ξ
    have hfun : (fun x : E8 => (f x : ℂ)) = (F_ℂ : E8 → ℂ) := funext hf_coe
    rw [hfun, ← SchwartzMap.fourier_coe]
    have hlin : (𝓕 F_ℂ) ξ =
        I * ((𝓕 (f₁ : E8 → ℂ)) ξ + (𝓕 (f₂ : E8 → ℂ)) ξ -
          2 * (𝓕 (f₃ : E8 → ℂ)) ξ + 2 * (𝓕 (f₄ : E8 → ℂ)) ξ) := by
      change (SchwartzMap.fourierTransformCLM ℂ (I • (f₁ + f₂ - (2 : ℂ) • f₃ + (2 : ℂ) • f₄))) ξ = _
      simp only [map_smul, map_add, map_sub, SchwartzMap.fourierTransformCLM_apply,
        SchwartzMap.fourier_coe, smul_apply, add_apply, sub_apply, smul_eq_mul]
    rw [hlin, hf_coe, hF_apply]
    have hF1 : (𝓕 (f₁ : E8 → ℂ)) ξ = (σ : ℂ) * f₂ ξ := by
      have hfun1 : (f₁ : E8 → ℂ) = fun x =>
          ∫ α in Set.Ioc (0 : ℝ) (π / 2),
            (g₁ (gamma1 α) * gamma1' α) * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ)) := funext hf₁
      have hm1 : AEStronglyMeasurable (fun α => g₁ (gamma1 α) * gamma1' α)
          (volume.restrict (Set.Ioc 0 (π / 2))) :=
        (h1_cont.mul hγ1'_cont.continuousOn).aestronglyMeasurable measurableSet_Ioc
      rw [hfun1, fourier_gaussianIntegral_E8 measurableSet_Ioc hm1 hγ1_cont.aestronglyMeasurable
        (fun α hα => gamma1_im_pos hα.1 hα.2) ?_ ξ, hf₂, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioc fun α hα => ?_
        rw [neg_one_div_gamma1, mul_assoc (g₁ (gamma1 α)), gamma1'_mul_inv_pow_four]
        have hs := hS1 α hα
        linear_combination (gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) * hs
      · let M : ℝ := C * (π / 2) ^ 4 * (((4 : ℕ).factorial : ℝ) * c⁻¹ ^ 4)
        have hmeas : AEStronglyMeasurable
            (fun α : ℝ => ‖g₁ (gamma1 α) * gamma1' α‖ * ((gamma1 α).im ^ 4)⁻¹)
            (volume.restrict (Set.Ioc 0 (π / 2))) := by
          have hm2 : ContinuousOn (fun α : ℝ => ((gamma1 α).im ^ 4)⁻¹) (Set.Ioc 0 (π / 2)) :=
            ((Complex.continuous_im.comp hγ1_cont).continuousOn.pow 4).inv₀
              (fun α hα => pow_ne_zero 4 (gamma1_im_pos hα.1 hα.2).ne')
          exact hm1.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioc)
        refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        have hα_pos : 0 < α := hα.1
        have hsin_pos : 0 < Real.sin α :=
          Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
        have hinv_le : (Real.sin α)⁻¹ ≤ (π / 2) * α⁻¹ := by
          have h1 := hsin_ge α hα
          rw [inv_le_comm₀ hsin_pos (by positivity)]
          calc ((π / 2) * α⁻¹)⁻¹ = (2 / π) * α := by field_simp
            _ ≤ Real.sin α := h1
        rw [gamma1_im, Real.norm_of_nonneg (by positivity), norm_mul, norm_gamma1', mul_one,
          ← inv_pow]
        have hp4 : (Real.sin α)⁻¹ ^ 4 ≤ (π / 2) ^ 4 * α⁻¹ ^ 4 := by
          calc (Real.sin α)⁻¹ ^ 4 ≤ ((π / 2) * α⁻¹) ^ 4 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv_le 4
            _ = (π / 2) ^ 4 * α⁻¹ ^ 4 := mul_pow _ _ _
        have hq4 := inv_pow_mul_exp_neg_inv_le 4 hc hα_pos
        calc ‖g₁ (gamma1 α)‖ * (Real.sin α)⁻¹ ^ 4
            ≤ (C * Real.exp (-c / α)) * ((π / 2) ^ 4 * α⁻¹ ^ 4) := by
              have := hb1 α hα; gcongr
          _ = C * (π / 2) ^ 4 * (α⁻¹ ^ 4 * Real.exp (-c / α)) := by ring
          _ ≤ M := by simp only [M]; gcongr
    have hF2 : (𝓕 (f₂ : E8 → ℂ)) ξ = (σ : ℂ) * f₁ ξ := by
      have hfun2 : (f₂ : E8 → ℂ) = fun x =>
          ∫ α in Set.Ioc (0 : ℝ) (π / 2),
            (g₂ (gamma2 α) * gamma2' α) * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ)) := funext hf₂
      have hm2' : AEStronglyMeasurable (fun α => g₂ (gamma2 α) * gamma2' α)
          (volume.restrict (Set.Ioc 0 (π / 2))) :=
        (h2_cont.mul hγ2'_cont.continuousOn).aestronglyMeasurable measurableSet_Ioc
      rw [hfun2, fourier_gaussianIntegral_E8 measurableSet_Ioc hm2' hγ2_cont.aestronglyMeasurable
        (fun α hα => gamma2_im_pos hα.1 hα.2) ?_ ξ, hf₁, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioc fun α hα => ?_
        rw [neg_one_div_gamma2, mul_assoc (g₂ (gamma2 α)), gamma2'_mul_inv_pow_four]
        have hs := hS2 α hα
        linear_combination (gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) * hs
      · let M : ℝ := C * (π / 2) ^ 4 * (((4 : ℕ).factorial : ℝ) * c⁻¹ ^ 4)
        have hmeas : AEStronglyMeasurable
            (fun α : ℝ => ‖g₂ (gamma2 α) * gamma2' α‖ * ((gamma2 α).im ^ 4)⁻¹)
            (volume.restrict (Set.Ioc 0 (π / 2))) := by
          have hm2 : ContinuousOn (fun α : ℝ => ((gamma2 α).im ^ 4)⁻¹) (Set.Ioc 0 (π / 2)) :=
            ((Complex.continuous_im.comp hγ2_cont).continuousOn.pow 4).inv₀
              (fun α hα => pow_ne_zero 4 (gamma2_im_pos hα.1 hα.2).ne')
          exact hm2'.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioc)
        refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
        have hα_pos : 0 < α := hα.1
        have hsin_pos : 0 < Real.sin α :=
          Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
        have hinv_le : (Real.sin α)⁻¹ ≤ (π / 2) * α⁻¹ := by
          have h1 := hsin_ge α hα
          rw [inv_le_comm₀ hsin_pos (by positivity)]
          calc ((π / 2) * α⁻¹)⁻¹ = (2 / π) * α := by field_simp
            _ ≤ Real.sin α := h1
        rw [gamma2_im, Real.norm_of_nonneg (by positivity), norm_mul, norm_gamma2', mul_one,
          ← inv_pow]
        have hp4 : (Real.sin α)⁻¹ ^ 4 ≤ (π / 2) ^ 4 * α⁻¹ ^ 4 := by
          calc (Real.sin α)⁻¹ ^ 4 ≤ ((π / 2) * α⁻¹) ^ 4 :=
                pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv_le 4
            _ = (π / 2) ^ 4 * α⁻¹ ^ 4 := mul_pow _ _ _
        have hq4 := inv_pow_mul_exp_neg_inv_le 4 hc hα_pos
        calc ‖g₂ (gamma2 α)‖ * (Real.sin α)⁻¹ ^ 4
            ≤ (C * Real.exp (-c / α)) * ((π / 2) ^ 4 * α⁻¹ ^ 4) := by
              have := hb2 α hα; gcongr
          _ = C * (π / 2) ^ 4 * (α⁻¹ ^ 4 * Real.exp (-c / α)) := by ring
          _ ≤ M := by simp only [M]; gcongr
    have hF3 : (𝓕 (f₃ : E8 → ℂ)) ξ = -(σ : ℂ) * f₄ ξ := by
      have hfun3 : (f₃ : E8 → ℂ) = fun x =>
          ∫ t in Set.Ioc (0 : ℝ) 1,
            (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := funext hf₃
      rw [hfun3, fourier_gaussianIntegral_E8 measurableSet_Ioc
        (h3_cont.aestronglyMeasurable measurableSet_Ioc)
        hIt_cont.aestronglyMeasurable
        (fun t ht => by simpa using ht.1) ?_ ξ,
        integral_Ioc_zero_one_eq_Ioi_one_inv, hf₄, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
        have hinv1 : -1 / (I * ((s⁻¹ : ℝ) : ℂ)) = I * (s : ℂ) := by
          push_cast; field_simp; simp [Complex.I_sq]
        have hpow4 : ((I * ((s⁻¹ : ℝ) : ℂ)) ^ 4)⁻¹ = (s : ℂ) ^ 4 := by
          push_cast; rw [mul_pow, Complex.I_pow_four, one_mul, inv_pow, inv_inv]
        rw [hinv1, hpow4]
        have hcoeff : (((s ^ 2)⁻¹ : ℝ) : ℂ) * (g₃ (I * ((s⁻¹ : ℝ) : ℂ)) * I * (s : ℂ) ^ 4) =
            ((s : ℂ) ^ 2 * g₃ (I * (s⁻¹ : ℂ))) * I := by
          push_cast; field_simp
        rw [← mul_assoc, hcoeff, hS3 s hs]
        ring
      · let M : ℝ := C * (((4 : ℕ).factorial : ℝ) * c⁻¹ ^ 4)
        have hmeas : AEStronglyMeasurable
            (fun t : ℝ => ‖g₃ (I * (t : ℂ)) * I‖ * ((I * (t : ℂ)).im ^ 4)⁻¹)
            (volume.restrict (Set.Ioc 0 1)) := by
          have hm1 : AEStronglyMeasurable (fun t : ℝ => g₃ (I * (t : ℂ)) * I)
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          h3_cont.aestronglyMeasurable measurableSet_Ioc
          have hm2 : ContinuousOn (fun t : ℝ => ((I * (t : ℂ)).im ^ 4)⁻¹) (Set.Ioc 0 1) :=
            ((Complex.continuous_im.comp hIt_cont).continuousOn.pow 4).inv₀
              (fun t ht => pow_ne_zero 4 (by simpa using ht.1.ne'))
          exact hm1.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioc)
        refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := ht.1
        rw [show (I * (t : ℂ)).im = t by simp, Real.norm_of_nonneg (by positivity),
          norm_mul, Complex.norm_I, mul_one, ← inv_pow]
        have hq4 := inv_pow_mul_exp_neg_inv_le 4 hc ht_pos
        calc ‖g₃ (I * (t : ℂ))‖ * t⁻¹ ^ 4
            ≤ (C * Real.exp (-c / t)) * t⁻¹ ^ 4 := by have := hb3 t ht; gcongr
          _ = C * (t⁻¹ ^ 4 * Real.exp (-c / t)) := by ring
          _ ≤ M := by simp only [M]; gcongr
    have hF4 : (𝓕 (f₄ : E8 → ℂ)) ξ = -(σ : ℂ) * f₃ ξ := by
      have hfun4 : (f₄ : E8 → ℂ) = fun x =>
          ∫ t in Set.Ioi (1 : ℝ),
            (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) := funext hf₄
      rw [hfun4, fourier_gaussianIntegral_E8 measurableSet_Ioi
        (h4_cont.aestronglyMeasurable measurableSet_Ioi)
        hIt_cont.aestronglyMeasurable
        (fun t ht => by simpa using zero_lt_one.trans ht) ?_ ξ,
        integral_Ioi_one_eq_Ioc_zero_one_inv, hf₃, ← integral_const_mul]
      · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
        have hinv1 : -1 / (I * ((t⁻¹ : ℝ) : ℂ)) = I * (t : ℂ) := by
          push_cast; field_simp; simp [Complex.I_sq]
        have hpow4 : ((I * ((t⁻¹ : ℝ) : ℂ)) ^ 4)⁻¹ = (t : ℂ) ^ 4 := by
          push_cast; rw [mul_pow, Complex.I_pow_four, one_mul, inv_pow, inv_inv]
        rw [hinv1, hpow4]
        have hcoeff : (((t ^ 2)⁻¹ : ℝ) : ℂ) * (g₄ (I * ((t⁻¹ : ℝ) : ℂ)) * I * (t : ℂ) ^ 4) =
            ((t : ℂ) ^ 2 * g₄ (I * (t⁻¹ : ℂ))) * I := by
          push_cast; field_simp
        rw [← mul_assoc, hcoeff, hS4 t ht]
        ring
      · have hmeas : AEStronglyMeasurable
            (fun t : ℝ => ‖g₄ (I * (t : ℂ)) * I‖ * ((I * (t : ℂ)).im ^ 4)⁻¹)
            (volume.restrict (Set.Ioi 1)) := by
          have hm1 : AEStronglyMeasurable (fun t : ℝ => g₄ (I * (t : ℂ)) * I)
              (volume.restrict (Set.Ioi 1)) :=
            h4_cont.aestronglyMeasurable measurableSet_Ioi
          have hm2 : ContinuousOn (fun t : ℝ => ((I * (t : ℂ)).im ^ 4)⁻¹) (Set.Ioi 1) :=
            ((Complex.continuous_im.comp hIt_cont).continuousOn.pow 4).inv₀
              (fun t ht => pow_ne_zero 4 (by simpa using (zero_lt_one.trans ht).ne'))
          exact hm1.norm.mul (hm2.aestronglyMeasurable measurableSet_Ioi)
        refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 1).const_mul C).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : (1 : ℝ) < t := ht
        have ht_pos : 0 < t := zero_lt_one.trans ht1
        rw [show (I * (t : ℂ)).im = t by simp, Real.norm_of_nonneg (by positivity),
          norm_mul, Complex.norm_I, mul_one]
        have hinv1 : (t ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1.le)
        calc ‖g₄ (I * (t : ℂ))‖ * (t ^ 4)⁻¹
            ≤ (C * Real.exp (-c * t)) * 1 := by have := hb4 t ht; gcongr
          _ = C * Real.exp (-c * t) := mul_one _
    rw [hF1, hF2, hF3, hF4]
    ring

/-! #### Instantiation of Viazovska's `+1`-eigenfunction `a` and `-1`-eigenfunction `b` -/

private def phi0C (z : ℂ) : ℂ := phi0 (UpperHalfPlane.ofComplex z)
private def aKernel1 (z : ℂ) : ℂ := (z + 1) ^ 2 * phi0C (-1 / (z + 1))
private def aKernel2 (z : ℂ) : ℂ := (z - 1) ^ 2 * phi0C (-1 / (z - 1))
private def aKernel3 (z : ℂ) : ℂ := z ^ 2 * phi0C (-1 / z)
private def aKernel4 (z : ℂ) : ℂ := phi0C z

private def psiIC (z : ℂ) : ℂ := psiI (UpperHalfPlane.ofComplex z)
private def psiSC (z : ℂ) : ℂ := psiS (UpperHalfPlane.ofComplex z)
private def psiTC (z : ℂ) : ℂ := psiT (UpperHalfPlane.ofComplex z)

private lemma phi0C_diff : DifferentiableOn ℂ phi0C upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff phi0_mdifferentiable

private lemma psiIC_diff : DifferentiableOn ℂ psiIC upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff psiI_mdifferentiable

private lemma psiSC_diff : DifferentiableOn ℂ psiSC upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff psiS_mdifferentiable

private lemma psiTC_diff : DifferentiableOn ℂ psiTC upperHalfPlaneSet :=
  differentiableOn_ofComplex_of_mdiff psiT_mdifferentiable

private lemma aKernel3_diff : DifferentiableOn ℂ aKernel3 upperHalfPlaneSet := by
  have hinv : DifferentiableOn ℂ (fun z : ℂ => -1 / z) upperHalfPlaneSet :=
    differentiableOn_const (-1 : ℂ) |>.div differentiableOn_id
      (fun z hz h0 => by simp [upperHalfPlaneSet, h0] at hz)
  have hmaps : Set.MapsTo (fun z : ℂ => -1 / z) upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz
    change 0 < (-1 / z).im
    rw [im_neg_inv_eq]
    have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr
      (fun h0 => by simp [upperHalfPlaneSet, h0] at hz)
    exact div_pos hz hnsq
  exact (differentiableOn_id.pow 2).mul (phi0C_diff.comp hinv hmaps)

private lemma aKernel1_diff : DifferentiableOn ℂ aKernel1 upperHalfPlaneSet := by
  have heq : aKernel1 = fun z => aKernel3 (z + 1) := rfl
  rw [heq]
  exact aKernel3_diff.comp (differentiableOn_id.add (differentiableOn_const 1))
    (fun z hz => by simpa [upperHalfPlaneSet] using hz)

private lemma aKernel2_diff : DifferentiableOn ℂ aKernel2 upperHalfPlaneSet := by
  have heq : aKernel2 = fun z => aKernel3 (z - 1) := rfl
  rw [heq]
  exact aKernel3_diff.comp (differentiableOn_id.sub (differentiableOn_const 1))
    (fun z hz => by simpa [upperHalfPlaneSet] using hz)

private lemma exists_a_spec :
    ∃ f : 𝓢(E8, ℝ),
      (∀ x : E8, (f x : ℂ) =
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in Set.Ioi (1 : ℝ),
                (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) ∧
      (∀ x y : E8, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ ξ : E8, 𝓕 (fun x : E8 => (f x : ℂ)) ξ = (1 : ℝ) * (f ξ : ℂ)) := by
  obtain ⟨C, hC, hphi0⟩ := exists_bound_phi0_of_half_le
  refine exists_schwartz_contour_eigenfunc
    aKernel1_diff.continuousOn aKernel2_diff.continuousOn aKernel3_diff.continuousOn
    (show ContinuousOn aKernel4 upperHalfPlaneSet from phi0C_diff.continuousOn)
    (C := 4 * C) (c := π) (by positivity) Real.pi_pos
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (σ := 1) ?_ ?_ ?_ ?_
  · intro α hα
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma1 α + 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma1 α + 1), hpos⟩
    have hphi : ‖phi0C (-1 / (gamma1 α + 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi0C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi0 w him.1).trans ?_
      gcongr
      rw [neg_div]
      have hpi := Real.pi_pos
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1
      rw [norm_gamma1, norm_one] at this; linarith
    unfold aKernel1
    rw [norm_mul, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 2 * ‖phi0C (-1 / (gamma1 α + 1))‖
        ≤ 2 ^ 2 * (C * Real.exp (-π / α)) := by gcongr
      _ = 4 * C * Real.exp (-π / α) := by ring
  · intro α hα
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma2 α - 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma2 α - 1), hpos⟩
    have hphi : ‖phi0C (-1 / (gamma2 α - 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi0C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi0 w him.1).trans ?_
      gcongr
      rw [neg_div]
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by
        have := Real.pi_pos; gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1
      rw [norm_gamma2, norm_one] at this; linarith
    unfold aKernel2
    rw [norm_mul, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 2 * ‖phi0C (-1 / (gamma2 α - 1))‖
        ≤ 2 ^ 2 * (C * Real.exp (-π / α)) := by gcongr
      _ = 4 * C * Real.exp (-π / α) := by ring
  · intro t ht
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < (I * ((t⁻¹ : ℝ) : ℂ)).im := by simpa using inv_pos.mpr ht.1
    set w : ℍ := ⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩
    have hw_im : w.im = t⁻¹ := by simp [w]
    have hw_half : 1 / 2 ≤ w.im := by
      rw [hw_im]; have : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2; linarith
    have hphi : ‖phi0C (-1 / (I * (t : ℂ)))‖ ≤ C * Real.exp (-π / t) := by
      rw [hinv, phi0C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi0 w hw_half).trans ?_
      gcongr
      rw [hw_im, div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr ht.1)
      linarith
    have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]; exact ht.2
    unfold aKernel3
    rw [norm_mul, norm_pow]
    calc ‖I * (t : ℂ)‖ ^ 2 * ‖phi0C (-1 / (I * (t : ℂ)))‖
        ≤ 1 ^ 2 * (C * Real.exp (-π / t)) := by gcongr
      _ ≤ 4 * C * Real.exp (-π / t) := by nlinarith [Real.exp_pos (-π / t)]
  · intro t ht
    have hpos : 0 < (I * (t : ℂ)).im := by simpa using zero_lt_one.trans ht
    set w : ℍ := ⟨I * (t : ℂ), hpos⟩
    have hw_im : w.im = t := by simp [w]
    unfold aKernel4 phi0C
    rw [ofComplex_eq_mk_of_im_pos hpos]
    refine (hphi0 w (by rw [hw_im]; linarith [ht.out])).trans ?_
    rw [hw_im]
    have hexp : Real.exp (-2 * π * t) ≤ Real.exp (-π * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, zero_lt_one.trans ht])
    nlinarith [Real.exp_pos (-π * t)]
  · intro α hα
    have him1 : 0 < (-1 / (gamma1 α + 1)).im := by
      linarith [(im_neg_inv_gamma1_add_one hα.1 hα.2).1]
    have him2 : 0 < (-1 / (gamma2 α - 1)).im := by
      linarith [(im_neg_inv_gamma2_sub_one hα.1 hα.2).1]
    have hw_eq : (⟨-1 / (gamma2 α - 1), him2⟩ : ℍ) = negConj ⟨-1 / (gamma1 α + 1), him1⟩ := by
      apply UpperHalfPlane.ext
      simp only [coe_negConj, map_div₀, map_neg, map_one, map_add]
      have hnc := negConj_gamma1 α
      have hne1 : gamma1 α + 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        simp only [Complex.add_im, gamma1_im, Complex.one_im, add_zero, Complex.zero_im] at this
        exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
      have hne2 : gamma2 α - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0
        simp only [Complex.sub_im, gamma2_im, Complex.one_im, sub_zero, Complex.zero_im] at this
        exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
      have hsub : gamma2 α - 1 = -(starRingEnd ℂ (gamma1 α) + 1) := by
        linear_combination hnc.symm
      rw [hsub]; field_simp
    unfold aKernel1 aKernel2 phi0C
    rw [ofComplex_eq_mk_of_im_pos him1, ofComplex_eq_mk_of_im_pos him2, hw_eq, phi0_negConj,
      map_mul, map_pow, map_add, map_one]
    have hsub : gamma2 α - 1 = -(starRingEnd ℂ (gamma1 α) + 1) := by
      linear_combination (negConj_gamma1 α).symm
    rw [hsub]; ring
  · intro t ht
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < t⁻¹ := inv_pos.mpr ht.1
    unfold aKernel3 phi0C
    rw [hinv, ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    have hsq : (I * (t : ℂ)) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [hsq, Complex.im_ofReal_mul, show (⟨I * ((t⁻¹ : ℝ) : ℂ), _⟩ : ℍ) = imPt t⁻¹ hpos from rfl,
      im_eq_zero_of_negConj_eq phi0_negConj t⁻¹ hpos, mul_zero]
  · intro t ht
    have hpos : 0 < t := zero_lt_one.trans ht
    unfold aKernel4 phi0C
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    exact im_eq_zero_of_negConj_eq phi0_negConj t hpos
  · intro α hα
    have him1 : 0 < (-1 / (gamma1 α + 1)).im := by
      linarith [(im_neg_inv_gamma1_add_one hα.1 hα.2).1]
    have him2 : 0 < (-1 / (gamma2 α - 1)).im := by
      linarith [(im_neg_inv_gamma2_sub_one hα.1 hα.2).1]
    have hu : gamma2 α ≠ 0 := fun h0 => by
      have := norm_gamma2 α; simp [h0] at this
    have hu1 : gamma2 α - 1 ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, gamma2_im, Complex.one_im, sub_zero, Complex.zero_im] at this
      exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
    have hw_eq : (⟨-1 / (gamma1 α + 1), him1⟩ : ℍ) =
        (-1 : ℝ) +ᵥ (⟨-1 / (gamma2 α - 1), him2⟩ : ℍ) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_neg, Complex.ofReal_one]
      rw [← neg_one_div_gamma2 α]
      have hsub : -1 / gamma2 α + 1 = (gamma2 α - 1) / gamma2 α := by field_simp; ring
      rw [hsub]
      field_simp
      ring
    unfold aKernel1 aKernel2 phi0C
    rw [ofComplex_eq_mk_of_im_pos him1, ofComplex_eq_mk_of_im_pos him2, hw_eq, phi0_vadd_neg_one,
      ← neg_one_div_gamma2 α]
    simp only [Complex.ofReal_one, one_mul]
    have hsq : gamma2 α ^ 2 * (-1 / gamma2 α + 1) ^ 2 = (gamma2 α - 1) ^ 2 := by
      field_simp; ring
    rw [← mul_assoc, hsq]
  · intro α hα
    have him1 : 0 < (-1 / (gamma1 α + 1)).im := by
      linarith [(im_neg_inv_gamma1_add_one hα.1 hα.2).1]
    have him2 : 0 < (-1 / (gamma2 α - 1)).im := by
      linarith [(im_neg_inv_gamma2_sub_one hα.1 hα.2).1]
    have hv : gamma1 α ≠ 0 := fun h0 => by
      have := norm_gamma1 α; simp [h0] at this
    have hv1 : gamma1 α + 1 ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, gamma1_im, Complex.one_im, add_zero, Complex.zero_im] at this
      exact (Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])).ne' this
    have hw_eq : (⟨-1 / (gamma2 α - 1), him2⟩ : ℍ) =
        (1 : ℝ) +ᵥ (⟨-1 / (gamma1 α + 1), him1⟩ : ℍ) := by
      apply UpperHalfPlane.ext
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one]
      rw [← neg_one_div_gamma1 α]
      have hsub : -1 / gamma1 α - 1 = -(gamma1 α + 1) / gamma1 α := by field_simp; ring
      rw [hsub]
      field_simp
      ring
    unfold aKernel1 aKernel2 phi0C
    rw [ofComplex_eq_mk_of_im_pos him1, ofComplex_eq_mk_of_im_pos him2, hw_eq, phi0_vadd_one,
      ← neg_one_div_gamma1 α]
    simp only [Complex.ofReal_one, one_mul]
    have hsq : gamma1 α ^ 2 * (-1 / gamma1 α - 1) ^ 2 = (gamma1 α + 1) ^ 2 := by
      field_simp; ring
    rw [← mul_assoc, hsq]
  · intro s hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
    have hinv : -1 / (I * (s⁻¹ : ℂ)) = I * (s : ℂ) := by field_simp; simp [Complex.I_sq]
    unfold aKernel3 aKernel4
    rw [hinv]
    simp only [Complex.ofReal_one]
    field_simp
    simp only [Complex.I_sq]; ring
  · intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hinv : -1 / (I * (t : ℂ)) = I * (t⁻¹ : ℂ) := by field_simp; simp [Complex.I_sq]
    unfold aKernel3 aKernel4
    rw [hinv]
    simp only [Complex.ofReal_one]
    ring_nf
    simp only [Complex.I_sq]; ring

/-- Viazovska's radial real Schwartz Fourier `+1`-eigenfunction `a` on `ℝ⁸`. -/
def a : 𝓢(E8, ℝ) := Classical.choose exists_a_spec

private theorem a_apply (x : E8) :
    (a x : ℂ) =
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in Set.Ioi (1 : ℝ),
              (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))) :=
  (Classical.choose_spec exists_a_spec).1 x

/-- Radial symmetry of `a` on `ℝ⁸`. -/
theorem a_radial (x y : E8) (hxy : ‖x‖ = ‖y‖) : a x = a y :=
  (Classical.choose_spec exists_a_spec).2.1 x y hxy

/-- Exact Fourier `+1`-eigenfunction identity `𝓕 a = +a` on `ℝ⁸`. -/
theorem fourier_a (ξ : E8) : 𝓕 (fun x : E8 => (a x : ℂ)) ξ = (a ξ : ℂ) := by
  have h := (Classical.choose_spec exists_a_spec).2.2 ξ
  change 𝓕 (fun x : E8 => (a x : ℂ)) ξ = (1 : ℝ) * (a ξ : ℂ) at h
  simpa using h

private lemma psiT_eq_neg_sq_mul_psiI_add_one (z : ℍ) :
    psiT z = -((z : ℂ) + 1) ^ 2 * psiI (ModularGroup.S • ((1 : ℝ) +ᵥ z)) := by
  rw [← psiS_vadd_one z]
  have h := z_sq_mul_psiI_S_smul ((1 : ℝ) +ᵥ z)
  have hv : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) + 1 := by
    simp [UpperHalfPlane.coe_vadd, add_comm]
  rw [hv] at h
  linear_combination h

private lemma psiT_eq_neg_sq_mul_psiI_sub_one (z : ℍ) :
    psiT z = -((z : ℂ) - 1) ^ 2 * psiI (ModularGroup.S • ((-1 : ℝ) +ᵥ z)) := by
  have hS : psiS ((-1 : ℝ) +ᵥ z) = psiT z := by
    have h := psiT_vadd_one ((-1 : ℝ) +ᵥ z)
    rw [vadd_vadd, add_neg_cancel, zero_vadd] at h
    exact h.symm
  rw [← hS]
  have h := z_sq_mul_psiI_S_smul ((-1 : ℝ) +ᵥ z)
  have hv : (((-1 : ℝ) +ᵥ z : ℍ) : ℂ) = (z : ℂ) - 1 := by
    simp [UpperHalfPlane.coe_vadd, sub_eq_add_neg, add_comm]
  rw [hv] at h
  linear_combination h

private lemma exists_b_spec :
    ∃ f : 𝓢(E8, ℝ),
      (∀ x : E8, (f x : ℂ) =
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
             2 * (∫ t in Set.Ioi (1 : ℝ),
                (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) ∧
      (∀ x y : E8, ‖x‖ = ‖y‖ → f x = f y) ∧
      (∀ ξ : E8, 𝓕 (fun x : E8 => (f x : ℂ)) ξ = (-1 : ℝ) * (f ξ : ℂ)) := by
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI_of_half_le
  refine exists_schwartz_contour_eigenfunc
    psiTC_diff.continuousOn psiTC_diff.continuousOn psiSC_diff.continuousOn
    psiIC_diff.continuousOn (C := 4 * C) (c := π / 2) (by positivity) (by positivity)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (σ := -1) ?_ ?_ ?_ ?_
  · intro α hα
    have hg1_pos := gamma1_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma1 α, hg1_pos⟩
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma1 α + 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma1 α + 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr
      rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma1 α + 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1
      rw [norm_gamma1, norm_one] at this; linarith
    unfold psiTC
    rw [ofComplex_eq_mk_of_im_pos hg1_pos, psiT_eq_neg_sq_mul_psiI_add_one z]
    change ‖-((gamma1 α + 1) ^ 2) * psiI w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 2 * ‖psiI w‖
        ≤ 2 ^ 2 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 4 * C * Real.exp (-(π / 2) / α) := by ring
  · intro α hα
    have hg2_pos := gamma2_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma2 α, hg2_pos⟩
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((-1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma2 α - 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_neg, Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma2 α - 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr
      rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma2 α - 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1
      rw [norm_gamma2, norm_one] at this; linarith
    unfold psiTC
    rw [ofComplex_eq_mk_of_im_pos hg2_pos, psiT_eq_neg_sq_mul_psiI_sub_one z]
    change ‖-((gamma2 α - 1) ^ 2) * psiI w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 2 * ‖psiI w‖
        ≤ 2 ^ 2 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 4 * C * Real.exp (-(π / 2) / α) := by ring
  · intro t ht
    have hpos : 0 < t := ht.1
    set z : ℍ := imPt t hpos
    have hS : ModularGroup.S • z = imPt t⁻¹ (inv_pos.mpr hpos) := by
      apply UpperHalfPlane.ext
      simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hEq : psiS z = ((t ^ 2 : ℝ) : ℂ) * psiI (imPt t⁻¹ (inv_pos.mpr hpos)) := by
      have h := z_sq_mul_psiI_S_smul z
      rw [hS] at h
      have hz2 : (z : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
        simp only [z, coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hz2] at h
      push_cast at h ⊢
      linear_combination h
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr hpos)).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ hpos).mpr ht.2
      simp [imPt]; linarith
    unfold psiSC
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    change ‖psiS z‖ ≤ _
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
    have hpsi := hpsiI (imPt t⁻¹ (inv_pos.mpr hpos)) hw_half
    have him : (imPt t⁻¹ (inv_pos.mpr hpos)).im = t⁻¹ := by simp [imPt]
    rw [him] at hpsi
    have hexp : Real.exp (-π * t⁻¹) ≤ Real.exp (-(π / 2) / t) := by
      apply Real.exp_le_exp.mpr
      rw [div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr hpos)
      linarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    calc t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr hpos))‖
        ≤ 1 * (C * Real.exp (-π * t⁻¹)) := by gcongr
      _ ≤ 4 * C * Real.exp (-(π / 2) / t) := by
          have := Real.exp_pos (-(π / 2) / t); nlinarith
  · intro t ht
    have hpos : 0 < t := zero_lt_one.trans ht
    unfold psiIC
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    have hpsi := hpsiI (imPt t hpos) (by simp [imPt]; linarith [ht.out])
    have him : (imPt t hpos).im = t := by simp [imPt]
    rw [him] at hpsi
    have hexp : Real.exp (-π * t) ≤ Real.exp (-(π / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hpos])
    change ‖psiI (imPt t hpos)‖ ≤ _
    nlinarith [Real.exp_pos (-(π / 2) * t)]
  · intro α hα
    have hg1 := gamma1_im_pos hα.1 hα.2
    have hg2 := gamma2_im_pos hα.1 hα.2
    have hnc : (⟨gamma2 α, hg2⟩ : ℍ) = negConj ⟨gamma1 α, hg1⟩ :=
      UpperHalfPlane.ext (negConj_gamma1 α).symm
    unfold psiTC
    rw [ofComplex_eq_mk_of_im_pos hg1, ofComplex_eq_mk_of_im_pos hg2, hnc, psiT_negConj]
  · intro t ht
    unfold psiSC
    rw [ofComplex_eq_mk_of_im_pos (by simpa using ht.1)]
    exact im_eq_zero_of_negConj_eq psiS_negConj t ht.1
  · intro t ht
    have hpos : 0 < t := zero_lt_one.trans ht
    unfold psiIC
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    exact im_eq_zero_of_negConj_eq psiI_negConj t hpos
  · intro α hα
    have hg1 := gamma1_im_pos hα.1 hα.2
    have hg2 := gamma2_im_pos hα.1 hα.2
    set z1 : ℍ := ⟨gamma1 α, hg1⟩
    set z2 : ℍ := ⟨gamma2 α, hg2⟩
    have hS : ModularGroup.S • z2 = z1 := by
      apply UpperHalfPlane.ext
      simp only [z1, z2, UpperHalfPlane.modular_S_smul]
      rw [inv_neg, ← one_div, ← neg_div]
      exact neg_one_div_gamma2 α
    unfold psiTC
    rw [ofComplex_eq_mk_of_im_pos hg1, ofComplex_eq_mk_of_im_pos hg2]
    change (z2 : ℂ) ^ 2 * psiT z1 = ((-1 : ℝ) : ℂ) * psiT z2
    rw [← hS, z_sq_mul_psiT_S_smul]
    simp
  · intro α hα
    have hg1 := gamma1_im_pos hα.1 hα.2
    have hg2 := gamma2_im_pos hα.1 hα.2
    set z1 : ℍ := ⟨gamma1 α, hg1⟩
    set z2 : ℍ := ⟨gamma2 α, hg2⟩
    have hS : ModularGroup.S • z1 = z2 := by
      apply UpperHalfPlane.ext
      simp only [z1, z2, UpperHalfPlane.modular_S_smul]
      rw [inv_neg, ← one_div, ← neg_div]
      exact neg_one_div_gamma1 α
    unfold psiTC
    rw [ofComplex_eq_mk_of_im_pos hg1, ofComplex_eq_mk_of_im_pos hg2]
    change (z1 : ℂ) ^ 2 * psiT z2 = ((-1 : ℝ) : ℂ) * psiT z1
    rw [← hS, z_sq_mul_psiT_S_smul]
    simp
  · intro s hs
    have hpos : 0 < s := zero_lt_one.trans hs
    have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hpos
    set z : ℍ := imPt s hpos
    have hS : ModularGroup.S • z = imPt s⁻¹ hinv_pos := by
      apply UpperHalfPlane.ext
      simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have h := z_sq_mul_psiS_S_smul z
    rw [hS] at h
    have hz2 : (z : ℂ) ^ 2 = -((s : ℂ) ^ 2) := by
      simp only [z, coe_imPt]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hz2] at h
    unfold psiSC psiIC
    rw [← Complex.ofReal_inv, ofComplex_eq_mk_of_im_pos (by simpa using hpos),
      ofComplex_eq_mk_of_im_pos (by simpa using hinv_pos)]
    change (s : ℂ) ^ 2 * psiS (imPt s⁻¹ hinv_pos) = -((-1 : ℝ) : ℂ) * psiI z
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul]
    linear_combination -h
  · intro t ht
    have hpos : 0 < t := ht.1
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr hpos
    set z : ℍ := imPt t hpos
    have hS : ModularGroup.S • z = imPt t⁻¹ hinv_pos := by
      apply UpperHalfPlane.ext
      simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have h := z_sq_mul_psiI_S_smul z
    rw [hS] at h
    have hz2 : (z : ℂ) ^ 2 = -((t : ℂ) ^ 2) := by
      simp only [z, coe_imPt]; ring_nf; simp only [Complex.I_sq]; ring
    rw [hz2] at h
    unfold psiSC psiIC
    rw [← Complex.ofReal_inv, ofComplex_eq_mk_of_im_pos (by simpa using hpos),
      ofComplex_eq_mk_of_im_pos (by simpa using hinv_pos)]
    change (t : ℂ) ^ 2 * psiI (imPt t⁻¹ hinv_pos) = -((-1 : ℝ) : ℂ) * psiS z
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, one_mul]
    linear_combination -h

/-- Viazovska's radial real Schwartz Fourier `-1`-eigenfunction `b` on `ℝ⁸`. -/
def b : 𝓢(E8, ℝ) := Classical.choose exists_b_spec

private theorem b_apply (x : E8) :
    (b x : ℂ) =
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in Set.Ioi (1 : ℝ),
              (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))) :=
  (Classical.choose_spec exists_b_spec).1 x

/-- Radial symmetry of `b` on `ℝ⁸`. -/
theorem b_radial (x y : E8) (hxy : ‖x‖ = ‖y‖) : b x = b y :=
  (Classical.choose_spec exists_b_spec).2.1 x y hxy

/-- Exact Fourier `-1`-eigenfunction identity `𝓕 b = -b` on `ℝ⁸`. -/
theorem fourier_b (ξ : E8) : 𝓕 (fun x : E8 => (b x : ℂ)) ξ = -(b ξ : ℂ) := by
  have h := (Classical.choose_spec exists_b_spec).2.2 ξ
  change 𝓕 (fun x : E8 => (b x : ℂ)) ξ = (-1 : ℝ) * (b ξ : ℂ) at h
  simpa using h

/-! ### Section 5: Laplace representations, values at `0`, double zeros, and Cohn–Elkies function -/

/-! #### Passing `ε → 0⁺` and `T → ∞` in the master contour identity -/

private lemma tendsto_sin_nhdsGT :
    Filter.Tendsto Real.sin (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [Real.sin_zero] using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    exact Real.sin_pos_of_pos_of_lt_pi hε.1 hε.2

private lemma tendsto_mul_exp_neg_div_nhdsGT {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Filter.Tendsto (fun ε : ℝ => C * Real.exp (-c / ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine squeeze_zero' ?_ ?_
    (show Filter.Tendsto (fun ε : ℝ => (C * c⁻¹) * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
      have hc' : Continuous (fun ε : ℝ => (C * c⁻¹) * ε) := continuous_const.mul continuous_id
      simpa using (hc'.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with ε _
    positivity
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1 := inv_pow_mul_exp_neg_inv_le 1 hc hε
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h1
    have h2 : Real.exp (-c / ε) ≤ c⁻¹ * ε := by
      have hm := mul_le_mul_of_nonneg_left h1 hε.le
      rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hm
      linarith
    calc C * Real.exp (-c / ε) ≤ C * (c⁻¹ * ε) := by gcongr
      _ = (C * c⁻¹) * ε := by ring

private lemma contour_sum_at_T
    {g₁ g₂ g₃ g₄ : ℂ → ℂ}
    (hg₃ : DifferentiableOn ℂ g₃ upperHalfPlaneSet)
    (hc1 : ContinuousOn g₁ upperHalfPlaneSet)
    (hc2 : ContinuousOn g₂ upperHalfPlaneSet)
    (hrel : ∀ z ∈ upperHalfPlaneSet, g₁ z + g₂ z - 2 * g₃ z = 2 * g₄ z)
    (hshift1 : ∀ z ∈ upperHalfPlaneSet, g₁ (z - 1) = g₃ z)
    (hshift2 : ∀ z ∈ upperHalfPlaneSet, g₂ (z + 1) = g₃ z)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hb1 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₁ (gamma1 α)‖ ≤ C * Real.exp (-c / α))
    (hb2 : ∀ α ∈ Set.Ioc (0 : ℝ) (π / 2), ‖g₂ (gamma2 α)‖ ≤ C * Real.exp (-c / α))
    (hb3 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g₃ (I * (t : ℂ))‖ ≤ C * Real.exp (-c / t))
    (hbot : ∀ (u ε : ℝ), 0 < ε → ε ≤ π / 2 → |u| ≤ 1 - Real.cos ε →
      ‖g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ ≤ C * Real.exp (-c / ε))
    (r : ℝ) {T : ℝ} (hT : 1 < T) :
    I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
            g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
         (∫ α in Set.Ioc (0 : ℝ) (π / 2),
            g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
         2 * (∫ t in Set.Ioc (0 : ℝ) 1,
            (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
         2 * (∫ t in (1 : ℝ)..T,
            (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (0 : ℝ) T,
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
  have hγ1_cont : Continuous gamma1 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).neg
  have hγ1'_cont : Continuous gamma1' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hγ2_cont : Continuous gamma2 :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hγ2'_cont : Continuous gamma2' :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hIt_cont : Continuous (fun t : ℝ => I * (t : ℂ)) :=
    continuous_const.mul Complex.continuous_ofReal
  have hi1 : IntegrableOn (fun α : ℝ =>
      g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ)))
      (Set.Ioc 0 (π / 2)) volume := by
    have hcont : ContinuousOn (fun α : ℝ =>
        g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ)))
        (Set.Ioc 0 (π / 2)) :=
      ((hc1.comp hγ1_cont.continuousOn
        (fun α (hα : α ∈ Set.Ioc 0 (π / 2)) => gamma1_im_pos hα.1 hα.2)).mul
        hγ1'_cont.continuousOn).mul (Complex.continuous_exp.comp
          ((continuous_const.mul hγ1_cont).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [norm_mul, norm_mul, norm_gamma1', mul_one, Complex.norm_exp]
    have hre : (π * I * gamma1 α * (r ^ 2 : ℂ)).re = -π * Real.sin α * r ^ 2 := by
      have : π * I * gamma1 α * (r ^ 2 : ℂ) = ((π * r ^ 2 : ℝ) : ℂ) * (I * gamma1 α) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma1_im]; ring
    rw [hre]
    have h1 : Real.exp (-c / α) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
    have h2 : Real.exp (-π * Real.sin α * r ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      have hnn : 0 ≤ π * Real.sin α * r ^ 2 := by positivity
      linarith
    calc ‖g₁ (gamma1 α)‖ * Real.exp (-π * Real.sin α * r ^ 2)
        ≤ (C * Real.exp (-c / α)) * 1 :=
          mul_le_mul (hb1 α hα) h2 (Real.exp_pos _).le (by positivity)
      _ ≤ C * 1 := by nlinarith
      _ = C := mul_one C
  have hi2 : IntegrableOn (fun α : ℝ =>
      g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ)))
      (Set.Ioc 0 (π / 2)) volume := by
    have hcont : ContinuousOn (fun α : ℝ =>
        g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ)))
        (Set.Ioc 0 (π / 2)) :=
      ((hc2.comp hγ2_cont.continuousOn
        (fun α (hα : α ∈ Set.Ioc 0 (π / 2)) => gamma2_im_pos hα.1 hα.2)).mul
        hγ2'_cont.continuousOn).mul (Complex.continuous_exp.comp
          ((continuous_const.mul hγ2_cont).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [norm_mul, norm_mul, norm_gamma2', mul_one, Complex.norm_exp]
    have hre : (π * I * gamma2 α * (r ^ 2 : ℂ)).re = -π * Real.sin α * r ^ 2 := by
      have : π * I * gamma2 α * (r ^ 2 : ℂ) = ((π * r ^ 2 : ℝ) : ℂ) * (I * gamma2 α) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, gamma2_im]; ring
    rw [hre]
    have h1 : Real.exp (-c / α) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc hα.1).le)
    have h2 : Real.exp (-π * Real.sin α * r ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])
      have hnn : 0 ≤ π * Real.sin α * r ^ 2 := by positivity
      linarith
    calc ‖g₂ (gamma2 α)‖ * Real.exp (-π * Real.sin α * r ^ 2)
        ≤ (C * Real.exp (-c / α)) * 1 :=
          mul_le_mul (hb2 α hα) h2 (Real.exp_pos _).le (by positivity)
      _ ≤ C * 1 := by nlinarith
      _ = C := mul_one C
  have hi3_base : IntegrableOn (fun t : ℝ =>
      g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ =>
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Ioc 0 1) :=
      (hg₃.continuousOn.comp hIt_cont.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt_cont).mul continuous_const)).continuousOn
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * t * r ^ 2 := by
      have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * t * r ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    have h1 : Real.exp (-c / t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (div_pos hc ht.1).le)
    have h2 : Real.exp (-π * t * r ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have ht0 : 0 < t := ht.1
      have hnn : 0 ≤ π * t * r ^ 2 := by positivity
      linarith
    calc ‖g₃ (I * (t : ℂ))‖ * Real.exp (-π * t * r ^ 2)
        ≤ (C * Real.exp (-c / t)) * 1 :=
          mul_le_mul (hb3 t ht) h2 (Real.exp_pos _).le (by positivity)
      _ ≤ C * 1 := by nlinarith
      _ = C := mul_one C
  have hi3 : IntegrableOn (fun t : ℝ =>
      (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 1) volume := by
    have hmul : IntegrableOn (fun t : ℝ =>
        I * (g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))))
        (Set.Ioc 0 1) volume := hi3_base.const_mul I
    exact IntegrableOn.congr_fun hmul (fun t _ => by ring) measurableSet_Ioc
  have hi3T : IntegrableOn (fun t : ℝ =>
      g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioc 0 T) volume := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
    refine hi3_base.union ?_
    have hcont : ContinuousOn (fun t : ℝ =>
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Icc 1 T) :=
      (hg₃.continuousOn.comp hIt_cont.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul hIt_cont).mul continuous_const)).continuousOn
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hT1 := tendsto_intervalIntegral_Ioc_left (by positivity : (0 : ℝ) < π / 2) hi1
  have hT2 := tendsto_intervalIntegral_Ioc_left (by positivity : (0 : ℝ) < π / 2) hi2
  have hT3 := (tendsto_intervalIntegral_Ioc_left zero_lt_one hi3).comp tendsto_sin_nhdsGT
  have hT3T := (tendsto_intervalIntegral_Ioc_left (zero_lt_one.trans hT) hi3T).comp
    tendsto_sin_nhdsGT
  have hbot1_lim : Filter.Tendsto (fun ε : ℝ =>
      cexp (-π * I * (r ^ 2 : ℂ)) *
        (∫ u in (0 : ℝ)..(1 - Real.cos ε),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_mul_exp_neg_div_nhdsGT hC hc)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε
    have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hcos_nn : 0 ≤ Real.cos ε :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε.1, Real.pi_pos], hε.2.le⟩
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [Real.pi_pos, hε.2])
    have hnormE : ‖cexp (-π * I * (r ^ 2 : ℂ))‖ = 1 := by
      rw [show -π * I * (r ^ 2 : ℂ) = ((-(π * r ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnormE, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..(1 - Real.cos ε),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))‖ ≤
        (C * Real.exp (-c / ε)) * |(1 - Real.cos ε) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      have habs : |u| ≤ 1 - Real.cos ε := by
        rw [abs_of_pos hu.1]; exact hu.2
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I)).re =
          -π * r ^ 2 * Real.sin ε := by
        have : π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I) =
            ((π * r ^ 2 : ℝ) : ℂ) * (-(Real.sin ε : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have he1 : Real.exp (-π * r ^ 2 * Real.sin ε) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * r ^ 2 * Real.sin ε := by positivity
        linarith
      calc ‖g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ * Real.exp (-π * r ^ 2 * Real.sin ε)
          ≤ (C * Real.exp (-c / ε)) * 1 :=
            mul_le_mul (hbot u ε hε.1 hε.2.le habs) he1 (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (-c / ε) := mul_one _
    have hlen : |(1 - Real.cos ε) - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ (C * Real.exp (-c / ε)) * |(1 - Real.cos ε) - 0| := hbound
      _ ≤ (C * Real.exp (-c / ε)) * 1 := by gcongr
      _ = C * Real.exp (-c / ε) := mul_one _
  have hbot2_lim : Filter.Tendsto (fun ε : ℝ =>
      cexp (π * I * (r ^ 2 : ℂ)) *
        (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_mul_exp_neg_div_nhdsGT hC hc)
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε
    have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
    have hcos_nn : 0 ≤ Real.cos ε :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hε.1, Real.pi_pos], hε.2.le⟩
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε.1 (by linarith [Real.pi_pos, hε.2])
    have hnormE : ‖cexp (π * I * (r ^ 2 : ℂ))‖ = 1 := by
      rw [show π * I * (r ^ 2 : ℂ) = ((π * r ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnormE, one_mul]
    have hbound : ‖∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
        g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))‖ ≤
        (C * Real.exp (-c / ε)) * |0 - (-(1 - Real.cos ε))| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      have habs : |u| ≤ 1 - Real.cos ε := by
        rw [abs_of_nonpos hu.2]; linarith [hu.1]
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I)).re =
          -π * r ^ 2 * Real.sin ε := by
        have : π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I) =
            ((π * r ^ 2 : ℝ) : ℂ) * (-(Real.sin ε : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have he1 : Real.exp (-π * r ^ 2 * Real.sin ε) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * r ^ 2 * Real.sin ε := by positivity
        linarith
      calc ‖g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ * Real.exp (-π * r ^ 2 * Real.sin ε)
          ≤ (C * Real.exp (-c / ε)) * 1 :=
            mul_le_mul (hbot u ε hε.1 hε.2.le habs) he1 (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (-c / ε) := mul_one _
    have hlen : |0 - (-(1 - Real.cos ε))| ≤ 1 := by
      rw [zero_sub, neg_neg, abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ (C * Real.exp (-c / ε)) * |0 - (-(1 - Real.cos ε))| := hbound
      _ ≤ (C * Real.exp (-c / ε)) * 1 := by gcongr
      _ = C * Real.exp (-c / ε) := mul_one _
  have hLHS_lim := (((hT1.add hT2).sub (hT3.const_mul 2)).add
    (tendsto_const_nhds (x := 2 * ∫ t in (1 : ℝ)..T,
      (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))))
  have hRHS_lim : Filter.Tendsto (fun ε : ℝ =>
      (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
        (∫ t in Real.sin ε..T,
          g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
      (∫ u in (0 : ℝ)..1,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
      cexp (-π * I * (r ^ 2 : ℂ)) *
        (∫ u in (0 : ℝ)..(1 - Real.cos ε),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) +
      cexp (π * I * (r ^ 2 : ℂ)) *
        (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
          g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
        (∫ t in Set.Ioc (0 : ℝ) T,
          g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
      (∫ u in (0 : ℝ)..1,
        (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
          g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) - 0 + 0)) :=
    (((hT3T.const_mul _).add tendsto_const_nhds).sub hbot1_lim).add hbot2_lim
  have hEv : (fun ε : ℝ =>
      (∫ α in ε..(π / 2),
        g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
      (∫ α in ε..(π / 2),
        g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
      2 * (∫ t in Real.sin ε..(1 : ℝ),
        (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
      2 * (∫ t in (1 : ℝ)..T,
        (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ =>
        (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I) *
          (∫ t in Real.sin ε..T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
        (∫ u in (0 : ℝ)..1,
          (g₃ ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
            g₃ ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) -
        cexp (-π * I * (r ^ 2 : ℂ)) *
          (∫ u in (0 : ℝ)..(1 - Real.cos ε),
            g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
              cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I))) +
        cexp (π * I * (r ^ 2 : ℂ)) *
          (∫ u in (-(1 - Real.cos ε))..(0 : ℝ),
            g₃ ((u : ℂ) + (Real.sin ε : ℂ) * I) *
              cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (Real.sin ε : ℂ) * I)))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 2)] with ε hε
    have hf := finite_contour_identity hg₃ hrel hshift1 hshift2 r hε.1 hε.2 hT
    have hE : ∀ z : ℂ, π * I * z * (r ^ 2 : ℂ) = π * I * (r ^ 2 : ℂ) * z := fun z => by ring
    have he1 : (∫ α in ε..(π / 2),
        g₁ (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) =
        ∫ α in ε..(π / 2),
          g₁ (gamma1 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma1 α) * gamma1' α :=
      intervalIntegral.integral_congr fun α _ => by rw [hE]; ring
    have he2 : (∫ α in ε..(π / 2),
        g₂ (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) =
        ∫ α in ε..(π / 2),
          g₂ (gamma2 α) * cexp (π * I * (r ^ 2 : ℂ) * gamma2 α) * gamma2' α :=
      intervalIntegral.integral_congr fun α _ => by rw [hE]; ring
    have he3 : (∫ t in Real.sin ε..(1 : ℝ),
        (g₃ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
        ∫ t in Real.sin ε..(1 : ℝ),
          g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I :=
      intervalIntegral.integral_congr fun t _ => by rw [hE]; ring
    have he4 : (∫ t in (1 : ℝ)..T,
        (g₄ (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
        ∫ t in (1 : ℝ)..T,
          g₄ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) * I :=
      intervalIntegral.integral_congr fun t _ => by rw [hE]; ring
    have he5 : (∫ t in Real.sin ε..T,
        g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) =
        ∫ t in Real.sin ε..T,
          g₃ (I * (t : ℂ)) * cexp (π * I * (r ^ 2 : ℂ) * (I * (t : ℂ))) :=
      intervalIntegral.integral_congr fun t _ => by rw [hE]
    rw [he1, he2, he3, he4, he5]
    exact hf
  have huniq := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hEv.symm)
  simp only [sub_zero, add_zero] at huniq
  have hmul := congrArg (fun w : ℂ => I * w) huniq
  rw [hmul, mul_add]
  congr 1
  calc I * (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * I *
          ∫ t in Set.Ioc (0 : ℝ) T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      = (-4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 * (I * I)) *
          ∫ t in Set.Ioc (0 : ℝ) T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)) := by ring
    _ = 4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          ∫ t in Set.Ioc (0 : ℝ) T,
            g₃ (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)) := by
          rw [Complex.I_mul_I]; ring

/-! #### Algebraic relations and bottom-bridge bounds for `a` and `b` kernels -/

private lemma aKernel_rel (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    aKernel1 z + aKernel2 z - 2 * aKernel3 z = 2 * aKernel4 z := by
  have hz' : 0 < z.im := hz
  set w : ℍ := ⟨z, hz'⟩
  have h1 : 0 < (-1 / (z + 1)).im := by
    rw [im_neg_inv_eq]
    have him : (z + 1).im = z.im := by simp
    have hnsq : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr fun h0 => by
      have := congrArg Complex.im h0; simp [him] at this; linarith
    rw [him]; exact div_pos hz' hnsq
  have h2 : 0 < (-1 / (z - 1)).im := by
    rw [im_neg_inv_eq]
    have him : (z - 1).im = z.im := by simp
    have hnsq : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr fun h0 => by
      have := congrArg Complex.im h0; simp [him] at this; linarith
    rw [him]; exact div_pos hz' hnsq
  have h3 : 0 < (-1 / z).im := by
    rw [im_neg_inv_eq]
    have hnsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr fun h0 => by
      simp [h0] at hz'
    exact div_pos hz' hnsq
  have hw1 : (⟨-1 / (z + 1), h1⟩ : ℍ) = ModularGroup.S • ((1 : ℝ) +ᵥ w) := by
    apply UpperHalfPlane.ext
    simp only [w, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
    rw [neg_div, one_div, ← inv_neg]; congr 1; ring
  have hw2 : (⟨-1 / (z - 1), h2⟩ : ℍ) = ModularGroup.S • ((-1 : ℝ) +ᵥ w) := by
    apply UpperHalfPlane.ext
    simp only [w, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_neg,
      Complex.ofReal_one]
    rw [neg_div, one_div, ← inv_neg]; congr 1; ring
  have hw3 : (⟨-1 / z, h3⟩ : ℍ) = ModularGroup.S • w := by
    apply UpperHalfPlane.ext
    simp only [w, UpperHalfPlane.modular_S_smul]
    rw [neg_div, one_div, inv_neg]
  unfold aKernel1 aKernel2 aKernel3 aKernel4 phi0C
  rw [ofComplex_eq_mk_of_im_pos h1, ofComplex_eq_mk_of_im_pos h2, ofComplex_eq_mk_of_im_pos h3,
    ofComplex_eq_mk_of_im_pos hz', hw1, hw2, hw3]
  have hsd := phi0_S_second_diff w
  change ((w : ℂ) + 1) ^ 2 * phi0 (ModularGroup.S • ((1 : ℝ) +ᵥ w)) +
      ((w : ℂ) - 1) ^ 2 * phi0 (ModularGroup.S • ((-1 : ℝ) +ᵥ w)) -
      2 * ((w : ℂ) ^ 2 * phi0 (ModularGroup.S • w)) = 2 * phi0 w
  linear_combination hsd

private lemma aKernel_shift1 (z : ℂ) (_ : z ∈ upperHalfPlaneSet) :
    aKernel1 (z - 1) = aKernel3 z := by
  simp [aKernel1, aKernel3]

private lemma aKernel_shift2 (z : ℂ) (_ : z ∈ upperHalfPlaneSet) :
    aKernel2 (z + 1) = aKernel3 z := by
  simp [aKernel2, aKernel3]

private lemma psiKernel_rel (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    psiTC z + psiTC z - 2 * psiSC z = 2 * psiIC z := by
  unfold psiTC psiSC psiIC
  rw [ofComplex_eq_mk_of_im_pos hz]
  linear_combination 2 * psiT_sub_psiS ⟨z, hz⟩

private lemma psiKernel_shift1 (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    psiTC (z - 1) = psiSC z := by
  have hz' : 0 < (z - 1).im := by simpa [upperHalfPlaneSet] using hz
  have heq : (⟨z - 1, hz'⟩ : ℍ) = (-1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_vadd]; ring
  unfold psiTC psiSC
  rw [ofComplex_eq_mk_of_im_pos hz', ofComplex_eq_mk_of_im_pos hz, heq, psiT_vadd_neg_one]

private lemma psiKernel_shift2 (z : ℂ) (hz : z ∈ upperHalfPlaneSet) :
    psiTC (z + 1) = psiSC z := by
  have hz' : 0 < (z + 1).im := by simpa [upperHalfPlaneSet] using hz
  have heq : (⟨z + 1, hz'⟩ : ℍ) = (1 : ℝ) +ᵥ (⟨z, hz⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_vadd, add_comm]
  unfold psiTC psiSC
  rw [ofComplex_eq_mk_of_im_pos hz', ofComplex_eq_mk_of_im_pos hz, heq, psiT_vadd_one]

private lemma norm_aKernel3_bot_le {C : ℝ}
    (hphi0 : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖phi0 z‖ ≤ C * Real.exp (-2 * π * z.im))
    {u ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ π / 2) (hu : |u| ≤ 1 - Real.cos ε) :
    ‖aKernel3 ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ ≤ 4 * C * Real.exp (-π / ε) := by
  set z : ℂ := (u : ℂ) + (Real.sin ε : ℂ) * I
  have him := im_neg_inv_of_abs_le hε0 hε hu
  have hpos : 0 < (-1 / z).im := by linarith
  set w : ℍ := ⟨-1 / z, hpos⟩
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε⟩
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hsin_nn : 0 ≤ Real.sin ε :=
    (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])).le
  have hz_le : ‖z‖ ≤ 2 := by
    have htri := norm_add_le (u : ℂ) ((Real.sin ε : ℂ) * I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsin_nn, Complex.norm_I, mul_one] at htri
    linarith
  have hphi : ‖phi0C (-1 / z)‖ ≤ C * Real.exp (-π / ε) := by
    rw [phi0C, ofComplex_eq_mk_of_im_pos hpos]
    refine (hphi0 w him.1).trans ?_
    have hC0 : 0 ≤ C := by
      have h0 := hphi0 (imPt 1 zero_lt_one) (by simp [imPt]; norm_num)
      have hp := Real.exp_pos (-2 * π * (imPt 1 zero_lt_one).im)
      nlinarith [norm_nonneg (phi0 (imPt 1 zero_lt_one))]
    gcongr
    rw [neg_div]
    have hpi := Real.pi_pos
    have hm : 2 * π * (1 / (2 * ε)) ≤ 2 * π * w.im := by gcongr; exact him.2
    have heq : 2 * π * (1 / (2 * ε)) = π / ε := by field_simp
    linarith
  unfold aKernel3
  rw [norm_mul, norm_pow]
  calc ‖z‖ ^ 2 * ‖phi0C (-1 / z)‖ ≤ 2 ^ 2 * (C * Real.exp (-π / ε)) := by gcongr
    _ = 4 * C * Real.exp (-π / ε) := by ring

private lemma norm_psiSC_bot_le {C : ℝ}
    (hpsiI : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiI z‖ ≤ C * Real.exp (-π * z.im))
    {u ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ π / 2) (hu : |u| ≤ 1 - Real.cos ε) :
    ‖psiSC ((u : ℂ) + (Real.sin ε : ℂ) * I)‖ ≤ 4 * C * Real.exp (-(π / 2) / ε) := by
  set z : ℂ := (u : ℂ) + (Real.sin ε : ℂ) * I
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hzim : z.im = Real.sin ε := by
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    ring
  have hz_pos : 0 < z.im := by rw [hzim]; exact hsin_pos
  set zh : ℍ := ⟨z, hz_pos⟩
  have him := im_neg_inv_of_abs_le hε0 hε hu
  have hSw_coe : ((ModularGroup.S • zh : ℍ) : ℂ) = -1 / z := by
    simp only [zh, UpperHalfPlane.modular_S_smul]; rw [inv_neg, ← one_div, ← neg_div]
  have hSw_im : (ModularGroup.S • zh).im = (-1 / z).im := congrArg Complex.im hSw_coe
  have hcos_nn : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hε⟩
  have hcos_le1 : Real.cos ε ≤ 1 := Real.cos_le_one ε
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hz_le : ‖z‖ ≤ 2 := by
    have htri := norm_add_le (u : ℂ) ((Real.sin ε : ℂ) * I)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsin_pos.le, Complex.norm_I, mul_one] at htri
    linarith
  have hpsi : ‖psiI (ModularGroup.S • zh)‖ ≤ C * Real.exp (-(π / 2) / ε) := by
    refine (hpsiI (ModularGroup.S • zh) (by rw [hSw_im]; exact him.1)).trans ?_
    have hC0 : 0 ≤ C := by
      have h0 := hpsiI (imPt 1 zero_lt_one) (by simp [imPt]; norm_num)
      have hp := Real.exp_pos (-π * (imPt 1 zero_lt_one).im)
      nlinarith [norm_nonneg (psiI (imPt 1 zero_lt_one))]
    gcongr
    rw [hSw_im, show -(π / 2) / ε = -(π * (1 / (2 * ε))) by ring]
    have hm : π * (1 / (2 * ε)) ≤ π * (-1 / z).im := by
      have := Real.pi_pos; gcongr; exact him.2
    linarith
  have heq : psiS zh = -(z ^ 2 * psiI (ModularGroup.S • zh)) := by
    have h := z_sq_mul_psiI_S_smul zh
    change z ^ 2 * psiI (ModularGroup.S • zh) = -psiS zh at h
    linear_combination h
  unfold psiSC
  rw [ofComplex_eq_mk_of_im_pos hz_pos]
  change ‖psiS zh‖ ≤ _
  rw [heq, norm_neg, norm_mul, norm_pow]
  calc ‖z‖ ^ 2 * ‖psiI (ModularGroup.S • zh)‖
      ≤ 2 ^ 2 * (C * Real.exp (-(π / 2) / ε)) := by gcongr
    _ = 4 * C * Real.exp (-(π / 2) / ε) := by ring

/-! #### Exact values at the origin: `a(0) = 8640 / π` and `b(0) = 0` -/

private lemma a_contour_at_T (r : ℝ) {T : ℝ} (hT : 1 < T) :
    I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
            aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
         (∫ α in Set.Ioc (0 : ℝ) (π / 2),
            aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
         2 * (∫ t in Set.Ioc (0 : ℝ) 1,
            (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
         2 * (∫ t in (1 : ℝ)..T,
            (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (0 : ℝ) T,
        aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
  obtain ⟨C, hC, hphi0⟩ := exists_bound_phi0_of_half_le
  refine contour_sum_at_T aKernel3_diff aKernel1_diff.continuousOn aKernel2_diff.continuousOn
    aKernel_rel aKernel_shift1 aKernel_shift2 (C := 4 * C) (c := π) (by positivity) Real.pi_pos
    ?_ ?_ ?_ (fun u ε hε0 hε hu => norm_aKernel3_bot_le hphi0 hε0 hε hu) r hT
  · intro α hα
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma1 α + 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma1 α + 1), hpos⟩
    have hphi : ‖phi0C (-1 / (gamma1 α + 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi0C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi0 w him.1).trans ?_
      gcongr; rw [neg_div]
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by
        have := Real.pi_pos; gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1; rw [norm_gamma1, norm_one] at this; linarith
    unfold aKernel1; rw [norm_mul, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 2 * ‖phi0C (-1 / (gamma1 α + 1))‖
        ≤ 2 ^ 2 * (C * Real.exp (-π / α)) := by gcongr
      _ = 4 * C * Real.exp (-π / α) := by ring
  · intro α hα
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    have hpos : 0 < (-1 / (gamma2 α - 1)).im := by linarith
    set w : ℍ := ⟨-1 / (gamma2 α - 1), hpos⟩
    have hphi : ‖phi0C (-1 / (gamma2 α - 1))‖ ≤ C * Real.exp (-π / α) := by
      rw [phi0C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi0 w him.1).trans ?_
      gcongr; rw [neg_div]
      have hm : 2 * π * (1 / (2 * α)) ≤ 2 * π * w.im := by
        have := Real.pi_pos; gcongr; exact him.2
      have heq : 2 * π * (1 / (2 * α)) = π / α := by field_simp
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1; rw [norm_gamma2, norm_one] at this; linarith
    unfold aKernel2; rw [norm_mul, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 2 * ‖phi0C (-1 / (gamma2 α - 1))‖
        ≤ 2 ^ 2 * (C * Real.exp (-π / α)) := by gcongr
      _ = 4 * C * Real.exp (-π / α) := by ring
  · intro t ht
    have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hpos : 0 < (I * ((t⁻¹ : ℝ) : ℂ)).im := by simpa using inv_pos.mpr ht.1
    set w : ℍ := ⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩
    have hw_im : w.im = t⁻¹ := by simp [w]
    have hw_half : 1 / 2 ≤ w.im := by
      rw [hw_im]; have : 1 ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2; linarith
    have hphi : ‖phi0C (-1 / (I * (t : ℂ)))‖ ≤ C * Real.exp (-π / t) := by
      rw [hinv, phi0C, ofComplex_eq_mk_of_im_pos hpos]
      refine (hphi0 w hw_half).trans ?_
      gcongr; rw [hw_im, div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr ht.1); linarith
    have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]; exact ht.2
    unfold aKernel3; rw [norm_mul, norm_pow]
    calc ‖I * (t : ℂ)‖ ^ 2 * ‖phi0C (-1 / (I * (t : ℂ)))‖
        ≤ 1 ^ 2 * (C * Real.exp (-π / t)) := by gcongr
      _ ≤ 4 * C * Real.exp (-π / t) := by nlinarith [Real.exp_pos (-π / t)]

private lemma b_contour_at_T (r : ℝ) {T : ℝ} (hT : 1 < T) :
    I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
            psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (r ^ 2 : ℂ))) +
         (∫ α in Set.Ioc (0 : ℝ) (π / 2),
            psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (r ^ 2 : ℂ))) -
         2 * (∫ t in Set.Ioc (0 : ℝ) 1,
            (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
         2 * (∫ t in (1 : ℝ)..T,
            (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))) =
    4 * ((Real.sin (π * r ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      (∫ t in Set.Ioc (0 : ℝ) T,
        psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) +
    I * (∫ u in (0 : ℝ)..1,
      (psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (r ^ 2 : ℂ)) -
        psiSC ((u : ℂ) - 1 + (T : ℂ) * I)) *
        cexp (π * I * (r ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) := by
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI_of_half_le
  refine contour_sum_at_T psiSC_diff psiTC_diff.continuousOn psiTC_diff.continuousOn
    psiKernel_rel psiKernel_shift1 psiKernel_shift2 (C := 4 * C) (c := π / 2)
    (by positivity) (by positivity)
    ?_ ?_ ?_ (fun u ε hε0 hε hu => norm_psiSC_bot_le hpsiI hε0 hε hu) r hT
  · intro α hα
    have hg1_pos := gamma1_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma1 α, hg1_pos⟩
    have him := im_neg_inv_gamma1_add_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma1 α + 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma1 α + 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr; rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma1 α + 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma1 α + 1‖ ≤ 2 := by
      have := norm_add_le (gamma1 α) 1; rw [norm_gamma1, norm_one] at this; linarith
    unfold psiTC
    rw [ofComplex_eq_mk_of_im_pos hg1_pos, psiT_eq_neg_sq_mul_psiI_add_one z]
    change ‖-((gamma1 α + 1) ^ 2) * psiI w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma1 α + 1‖ ^ 2 * ‖psiI w‖ ≤ 2 ^ 2 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 4 * C * Real.exp (-(π / 2) / α) := by ring
  · intro α hα
    have hg2_pos := gamma2_im_pos hα.1 hα.2
    set z : ℍ := ⟨gamma2 α, hg2_pos⟩
    have him := im_neg_inv_gamma2_sub_one hα.1 hα.2
    set w : ℍ := ModularGroup.S • ((-1 : ℝ) +ᵥ z)
    have hw_coe : (w : ℂ) = -1 / (gamma2 α - 1) := by
      simp only [w, z, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_vadd,
        Complex.ofReal_neg, Complex.ofReal_one, neg_div, one_div]
      rw [← inv_neg]; congr 1; ring
    have hw_im : w.im = (-1 / (gamma2 α - 1)).im := congrArg Complex.im hw_coe
    have hpsi : ‖psiI w‖ ≤ C * Real.exp (-(π / 2) / α) := by
      refine (hpsiI w (by rw [hw_im]; exact him.1)).trans ?_
      gcongr; rw [hw_im, show -(π / 2) / α = -(π * (1 / (2 * α))) by ring]
      have hm : π * (1 / (2 * α)) ≤ π * (-1 / (gamma2 α - 1)).im := by
        have := Real.pi_pos; gcongr; exact him.2
      linarith
    have hn : ‖gamma2 α - 1‖ ≤ 2 := by
      have := norm_sub_le (gamma2 α) 1; rw [norm_gamma2, norm_one] at this; linarith
    unfold psiTC
    rw [ofComplex_eq_mk_of_im_pos hg2_pos, psiT_eq_neg_sq_mul_psiI_sub_one z]
    change ‖-((gamma2 α - 1) ^ 2) * psiI w‖ ≤ _
    rw [norm_mul, norm_neg, norm_pow]
    calc ‖gamma2 α - 1‖ ^ 2 * ‖psiI w‖ ≤ 2 ^ 2 * (C * Real.exp (-(π / 2) / α)) := by gcongr
      _ = 4 * C * Real.exp (-(π / 2) / α) := by ring
  · intro t ht
    have hpos : 0 < t := ht.1
    set z : ℍ := imPt t hpos
    have hS : ModularGroup.S • z = imPt t⁻¹ (inv_pos.mpr hpos) := by
      apply UpperHalfPlane.ext
      simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast; field_simp; simp [Complex.I_sq]
    have hEq : psiS z = ((t ^ 2 : ℝ) : ℂ) * psiI (imPt t⁻¹ (inv_pos.mpr hpos)) := by
      have h := z_sq_mul_psiI_S_smul z
      rw [hS] at h
      have hz2 : (z : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
        simp only [z, coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
      rw [hz2] at h; push_cast at h ⊢; linear_combination h
    have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr hpos)).im := by
      have : 1 ≤ t⁻¹ := (one_le_inv₀ hpos).mpr ht.2
      simp [imPt]; linarith
    unfold psiSC
    rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
    change ‖psiS z‖ ≤ _
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
    have hpsi := hpsiI (imPt t⁻¹ (inv_pos.mpr hpos)) hw_half
    have him : (imPt t⁻¹ (inv_pos.mpr hpos)).im = t⁻¹ := by simp [imPt]
    rw [him] at hpsi
    have hexp : Real.exp (-π * t⁻¹) ≤ Real.exp (-(π / 2) / t) := by
      apply Real.exp_le_exp.mpr; rw [div_eq_mul_inv]
      have := mul_pos Real.pi_pos (inv_pos.mpr hpos); linarith
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    calc t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr hpos))‖
        ≤ 1 * (C * Real.exp (-π * t⁻¹)) := by gcongr
      _ ≤ 4 * C * Real.exp (-(π / 2) / t) := by
          have := Real.exp_pos (-(π / 2) / t); nlinarith

private lemma aKernel3_eq_expand {z : ℂ} (hz : 0 < z.im) :
    aKernel3 z =
      z ^ 2 * phi0 ⟨z, hz⟩ - (12 * I / π) * z * phiM2 ⟨z, hz⟩ -
        (36 / (π : ℂ) ^ 2) * phiM4 ⟨z, hz⟩ := by
  have hinv : 0 < (-1 / z).im := by
    rw [im_neg_inv_eq]
    exact div_pos hz (Complex.normSq_pos.mpr fun h0 => by simp [h0] at hz)
  have hS : (⟨-1 / z, hinv⟩ : ℍ) = ModularGroup.S • (⟨z, hz⟩ : ℍ) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.modular_S_smul]; rw [inv_neg, ← one_div, ← neg_div]
  unfold aKernel3 phi0C
  rw [ofComplex_eq_mk_of_im_pos hinv, hS]
  exact z_sq_mul_phi0_S_smul ⟨z, hz⟩

private lemma integrableOn_aKernel4_Ioi (r : ℝ) :
    IntegrableOn (fun t : ℝ =>
      (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioi 1) volume := by
  obtain ⟨C, hC, hphi0⟩ := exists_bound_phi0_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hcont : ContinuousOn (fun t : ℝ =>
      (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Ioi 1) :=
    ((phi0C_diff.continuousOn.comp hIt.continuousOn
      (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
      continuousOn_const).mul (Complex.continuous_exp.comp
        ((continuous_const.mul hIt).mul continuous_const)).continuousOn
  refine ((integrableOn_exp_mul_Ioi (a := -(2 * π))
      (by linarith [Real.pi_pos]) 1).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
  have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * t * r ^ 2 := by
    have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * t * r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [this, Complex.ofReal_re]
  rw [hre]
  have he1 : Real.exp (-π * t * r ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ π * t * r ^ 2 := by positivity
    linarith
  unfold aKernel4 phi0C
  rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
  have hb := hphi0 (imPt t hpos) (by simp [imPt]; linarith [ht.out])
  simp only [imPt] at hb
  calc ‖phi0 ⟨I * (t : ℂ), _⟩‖ * Real.exp (-π * t * r ^ 2)
      ≤ (C * Real.exp (-2 * π * t)) * 1 :=
        mul_le_mul (by simpa using hb) he1 (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (-(2 * π) * t) := by rw [mul_one]; congr 2; ring

private lemma integrableOn_psiIC_Ioi (r : ℝ) :
    IntegrableOn (fun t : ℝ =>
      (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)))
      (Set.Ioi 1) volume := by
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hcont : ContinuousOn (fun t : ℝ =>
      (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ))) (Set.Ioi 1) :=
    ((psiIC_diff.continuousOn.comp hIt.continuousOn
      (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
      continuousOn_const).mul (Complex.continuous_exp.comp
        ((continuous_const.mul hIt).mul continuous_const)).continuousOn
  refine ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) 1).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
  have hre : (π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ)).re = -π * t * r ^ 2 := by
    have : π * I * (I * (t : ℂ)) * (r ^ 2 : ℂ) = ((-π * t * r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [this, Complex.ofReal_re]
  rw [hre]
  have he1 : Real.exp (-π * t * r ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ π * t * r ^ 2 := by positivity
    linarith
  unfold psiIC
  rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
  have hb := hpsiI (imPt t hpos) (by simp [imPt]; linarith [ht.out])
  simp only [imPt] at hb
  calc ‖psiI ⟨I * (t : ℂ), _⟩‖ * Real.exp (-π * t * r ^ 2)
      ≤ (C * Real.exp (-π * t)) * 1 :=
        mul_le_mul (by simpa using hb) he1 (Real.exp_pos _).le (by positivity)
    _ = C * Real.exp (-π * t) := mul_one _

private lemma tendsto_const_mul_exp_neg_atTop {C c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun T : ℝ => C * Real.exp (-c * T)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun T : ℝ => -c * T) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

/-- Exact value at the origin: `a(0) = 8640 / π`. -/
theorem a_zero : a 0 = 8640 / π := by
  apply Complex.ofReal_injective
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ)))))
      Filter.atTop (nhds (a 0 : ℂ)) := by
    have h4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_aKernel4_Ioi 0)
    have hc0 : Filter.Tendsto (fun _ : ℝ =>
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
        2 * (∫ t in Set.Ioc (0 : ℝ) 1,
          (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))
        Filter.atTop (nhds _) := tendsto_const_nhds
    have hlim := (hc0.add (h4.const_mul 2)).const_mul I
    convert hlim using 1
    rw [a_apply 0]; simp
  obtain ⟨C0, hC0, hphi0⟩ := exists_bound_phi0_of_half_le
  obtain ⟨C2, hC2, hphiM2⟩ := exists_bound_phiM2_sub_720_of_half_le
  have hRHS : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (aKernel3 ((u : ℂ) + (T : ℂ) * I) - aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I))))
      Filter.atTop (nhds ((8640 / π : ℝ) : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let M : ℝ := 5 * C0 * (π⁻¹) + (12 / π) * C2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := M) Real.pi_pos)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hconst : ((8640 / π : ℝ) : ℂ) =
        I * (∫ _u in (0 : ℝ)..1, (-(12 * I / (π : ℂ)) * 720)) := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, Complex.ofReal_one, one_mul]
      push_cast; field_simp; ring_nf; simp only [Complex.I_sq]; ring
    rw [hconst, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    have hint_diff : IntervalIntegrable (fun u : ℝ =>
        aKernel3 ((u : ℂ) + (T : ℂ) * I) - aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (aKernel3_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).sub
        (aKernel3_diff.continuousOn.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
          (fun u _ => by simpa [upperHalfPlaneSet] using hT0))
    rw [← intervalIntegral.integral_sub hint_diff intervalIntegrable_const]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        ((aKernel3 ((u : ℂ) + (T : ℂ) * I) - aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) -
          (-(12 * I / (π : ℂ)) * 720))‖ ≤ (M * Real.exp (-π * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hz1 : 0 < ((u : ℂ) + (T : ℂ) * I).im := by simpa using hT0
      have hz2 : 0 < ((u : ℂ) - 1 + (T : ℂ) * I).im := by simpa using hT0
      set w1 : ℍ := ⟨(u : ℂ) + (T : ℂ) * I, hz1⟩
      set w2 : ℍ := ⟨(u : ℂ) - 1 + (T : ℂ) * I, hz2⟩
      have hw_eq : w2 = (-1 : ℝ) +ᵥ w1 := by
        apply UpperHalfPlane.ext
        simp [w1, w2, UpperHalfPlane.coe_vadd]; ring
      rw [aKernel3_eq_expand hz1, aKernel3_eq_expand hz2]
      change ‖(((w1 : ℂ) ^ 2 * phi0 w1 - (12 * I / π) * (w1 : ℂ) * phiM2 w1 -
            (36 / (π : ℂ) ^ 2) * phiM4 w1) -
          ((w2 : ℂ) ^ 2 * phi0 w2 - (12 * I / π) * (w2 : ℂ) * phiM2 w2 -
            (36 / (π : ℂ) ^ 2) * phiM4 w2)) - (-(12 * I / π) * 720)‖ ≤ _
      rw [hw_eq, phi0_vadd_neg_one, phiM2_vadd_neg_one, phiM4_vadd_neg_one]
      have hw2_coe : (((-1 : ℝ) +ᵥ w1 : ℍ) : ℂ) = (w1 : ℂ) - 1 := by
        simp [UpperHalfPlane.coe_vadd]; ring
      rw [hw2_coe]
      have halg : (((w1 : ℂ) ^ 2 * phi0 w1 - (12 * I / π) * (w1 : ℂ) * phiM2 w1 -
            (36 / (π : ℂ) ^ 2) * phiM4 w1) -
          (((w1 : ℂ) - 1) ^ 2 * phi0 w1 - (12 * I / π) * ((w1 : ℂ) - 1) * phiM2 w1 -
            (36 / (π : ℂ) ^ 2) * phiM4 w1)) - (-(12 * I / π) * 720) =
          (2 * (w1 : ℂ) - 1) * phi0 w1 - (12 * I / π) * (phiM2 w1 - 720) := by ring
      rw [halg]
      have hw1_im : w1.im = T := by simp [w1]
      have hw1_half : 1 / 2 ≤ w1.im := by rw [hw1_im]; linarith
      have hb0 := hphi0 w1 hw1_half
      have hb2 := hphiM2 w1 hw1_half
      rw [hw1_im] at hb0 hb2
      have hlin : ‖2 * (w1 : ℂ) - 1‖ ≤ 5 * T := by
        have heq : 2 * (w1 : ℂ) - 1 = (((2 * u - 1 : ℝ) : ℂ)) + ((2 * T : ℝ) : ℂ) * I := by
          simp only [w1]; push_cast; ring
        rw [heq]
        have htri := norm_add_le (((2 * u - 1 : ℝ) : ℂ)) (((2 * T : ℝ) : ℂ) * I)
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Complex.norm_I, mul_one] at htri
        have habs : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
        linarith
      have hTexp : T * Real.exp (-2 * π * T) ≤ π⁻¹ * Real.exp (-π * T) := by
        have hpe := pow_mul_exp_neg_le 1 Real.pi_pos hT0.le
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
        have hsplit : Real.exp (-2 * π * T) = Real.exp (-π * T) * Real.exp (-π * T) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        calc T * (Real.exp (-π * T) * Real.exp (-π * T))
            = (T * Real.exp (-π * T)) * Real.exp (-π * T) := by ring
          _ ≤ π⁻¹ * Real.exp (-π * T) := by gcongr
      have htri := norm_sub_le ((2 * (w1 : ℂ) - 1) * phi0 w1) ((12 * I / π) * (phiM2 w1 - 720))
      rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at htri
      have hm1 : ‖2 * (w1 : ℂ) - 1‖ * ‖phi0 w1‖ ≤ 5 * C0 * π⁻¹ * Real.exp (-π * T) := by
        calc ‖2 * (w1 : ℂ) - 1‖ * ‖phi0 w1‖ ≤ (5 * T) * (C0 * Real.exp (-2 * π * T)) := by gcongr
          _ = 5 * C0 * (T * Real.exp (-2 * π * T)) := by ring
          _ ≤ 5 * C0 * (π⁻¹ * Real.exp (-π * T)) := by gcongr
          _ = 5 * C0 * π⁻¹ * Real.exp (-π * T) := by ring
      have hm2 : 12 / π * ‖phiM2 w1 - 720‖ ≤ (12 / π) * C2 * Real.exp (-π * T) := by
        have hpos : 0 ≤ 12 / π := by positivity
        calc 12 / π * ‖phiM2 w1 - 720‖ ≤ 12 / π * (C2 * Real.exp (-π * T)) := by gcongr
          _ = (12 / π) * C2 * Real.exp (-π * T) := by ring
      simp only [M]; linarith
    simpa using hbound
  have hEv : (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        I * (∫ u in (0 : ℝ)..1,
          (aKernel3 ((u : ℂ) + (T : ℂ) * I) - aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    simpa using a_contour_at_T 0 hT
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)

/-- Exact value at the origin: `b(0) = 0`. -/
theorem b_zero : b 0 = 0 := by
  apply Complex.ofReal_injective
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ)))))
      Filter.atTop (nhds (b 0 : ℂ)) := by
    have h4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_psiIC_Ioi 0)
    have hc0 : Filter.Tendsto (fun _ : ℝ =>
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
        (∫ α in Set.Ioc (0 : ℝ) (π / 2),
          psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
        2 * (∫ t in Set.Ioc (0 : ℝ) 1,
          (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))
        Filter.atTop (nhds _) := tendsto_const_nhds
    have hlim := (hc0.add (h4.const_mul 2)).const_mul I
    convert hlim using 1
    rw [b_apply 0]; simp
  obtain ⟨C, hC, hpsiI⟩ := exists_bound_psiI_of_half_le
  have hRHS : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (psiSC ((u : ℂ) + (T : ℂ) * I) - psiSC ((u : ℂ) - 1 + (T : ℂ) * I))))
      Filter.atTop (nhds ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := C) Real.pi_pos)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (psiSC ((u : ℂ) + (T : ℂ) * I) - psiSC ((u : ℂ) - 1 + (T : ℂ) * I))‖ ≤
        (C * Real.exp (-π * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
      have hz1 : 0 < ((u : ℂ) + (T : ℂ) * I).im := by simpa using hT0
      have hz2 : 0 < ((u : ℂ) - 1 + (T : ℂ) * I).im := by simpa using hT0
      set w1 : ℍ := ⟨(u : ℂ) + (T : ℂ) * I, hz1⟩
      set w2 : ℍ := ⟨(u : ℂ) - 1 + (T : ℂ) * I, hz2⟩
      have hw_eq : w1 = (1 : ℝ) +ᵥ w2 := by
        apply UpperHalfPlane.ext
        simp [w1, w2, UpperHalfPlane.coe_vadd]; ring
      have hS2 : psiS w2 = psiT w1 := by
        have h := psiT_vadd_one w2
        rw [← hw_eq] at h
        exact h.symm
      unfold psiSC
      rw [ofComplex_eq_mk_of_im_pos hz1, ofComplex_eq_mk_of_im_pos hz2]
      change ‖psiS w1 - psiS w2‖ ≤ _
      rw [hS2,
        show psiS w1 - psiT w1 = -psiI w1 by linear_combination -(psiT_sub_psiS w1), norm_neg]
      have hw1_im : w1.im = T := by simp [w1]
      simpa [hw1_im] using hpsiI w1 (by rw [hw1_im]; linarith)
    simpa using hbound
  have hEv : (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (0 ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (0 ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (0 ^ 2 : ℂ))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        I * (∫ u in (0 : ℝ)..1,
          (psiSC ((u : ℂ) + (T : ℂ) * I) - psiSC ((u : ℂ) - 1 + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    simpa using b_contour_at_T 0 hT
  exact tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)

/-! #### Laplace representations of `a(x)` and `b(x)` for `‖x‖ > √2` and double zeros -/

private lemma exists_bound_aKernel3_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 1 → 1 / 2 ≤ z.im →
      ‖aKernel3 z‖ ≤ C * Real.exp (2 * π * z.im) := by
  obtain ⟨C0, hC0, hphi0⟩ := exists_bound_phi0_of_half_le
  obtain ⟨C2, hC2, hphiM2⟩ := exists_bound_phiM2_sub_720_of_half_le
  obtain ⟨C4, hC4, hphiM4⟩ := exists_bound_phiM4_of_half_le
  let C : ℝ := 4 * C0 * (2 * π)⁻¹ ^ 2 * 2 + (12 / π) * (C2 + 720) * 2 * (2 * π)⁻¹ +
    (36 / π ^ 2) * C4 + 4 * C0 + (12 / π) * (C2 + 720)
  refine ⟨C, by positivity, fun z hre him => ?_⟩
  have hz_pos : 0 < z.im := by linarith
  set w : ℍ := ⟨z, hz_pos⟩
  have hw_im : w.im = z.im := rfl
  rw [aKernel3_eq_expand hz_pos]
  have hz_le : ‖z‖ ≤ 1 + z.im := by
    have heq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    have htri := norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
    rw [← heq, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le, Complex.norm_I, mul_one] at htri
    linarith
  have h1z : 1 + z.im ≤ 3 * z.im := by linarith
  have hz_le3 : ‖z‖ ≤ 3 * z.im := hz_le.trans h1z
  have hphi0_b := hphi0 w him
  have hphiM2_b : ‖phiM2 w‖ ≤ C2 + 720 := by
    have h1 := hphiM2 w him
    have he1 : Real.exp (-π * w.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hz_pos])
    have htri := norm_add_le (phiM2 w - 720) 720
    simp only [sub_add_cancel, Complex.norm_ofNat] at htri
    nlinarith
  have hphiM4_b := hphiM4 w him
  rw [hw_im] at hphi0_b hphiM4_b
  have he_ge1 : (1 : ℝ) ≤ Real.exp (2 * π * z.im) :=
    Real.one_le_exp (by positivity)
  have hterm1 : ‖z ^ 2 * phi0 w‖ ≤
      (4 * C0 * (2 * π)⁻¹ ^ 2 * 2 + 4 * C0) * Real.exp (2 * π * z.im) := by
    rw [norm_mul, norm_pow]
    have hp2 := pow_mul_exp_neg_le 2 (by positivity : (0 : ℝ) < 2 * π) hz_pos.le
    simp only [Nat.factorial_two, Nat.cast_ofNat] at hp2
    have h9 : ‖z‖ ^ 2 ≤ 9 * z.im ^ 2 := by
      calc ‖z‖ ^ 2 ≤ (3 * z.im) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le3 2
        _ = 9 * z.im ^ 2 := by ring
    have h9_le : 9 * z.im ^ 2 * Real.exp (-2 * π * z.im) ≤
        9 * (2 * (2 * π)⁻¹ ^ 2) := by
      have : z.im ^ 2 * Real.exp (-(2 * π) * z.im) ≤ 2 * (2 * π)⁻¹ ^ 2 := hp2
      have heq : -2 * π * z.im = -(2 * π) * z.im := by ring
      rw [heq]; linarith
    have hpi_le : (2 * π)⁻¹ ^ 2 ≤ 1 / 4 := by
      have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
      have h1 : (2 * π)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      calc (2 * π)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 1 / 4 := by norm_num
    have hsmall : 9 * (2 * (2 * π)⁻¹ ^ 2) * C0 ≤ (4 * C0 * (2 * π)⁻¹ ^ 2 * 2 + 4 * C0) := by
      nlinarith
    calc ‖z‖ ^ 2 * ‖phi0 w‖ ≤ (9 * z.im ^ 2) * (C0 * Real.exp (-2 * π * z.im)) := by gcongr
      _ = (9 * z.im ^ 2 * Real.exp (-2 * π * z.im)) * C0 := by ring
      _ ≤ (9 * (2 * (2 * π)⁻¹ ^ 2)) * C0 := by gcongr
      _ ≤ (4 * C0 * (2 * π)⁻¹ ^ 2 * 2 + 4 * C0) * 1 := by linarith
      _ ≤ (4 * C0 * (2 * π)⁻¹ ^ 2 * 2 + 4 * C0) * Real.exp (2 * π * z.im) := by gcongr
  have hterm2 : ‖(12 * I / π) * z * phiM2 w‖ ≤
      ((12 / π) * (C2 + 720) * 2 * (2 * π)⁻¹ + (12 / π) * (C2 + 720)) *
        Real.exp (2 * π * z.im) := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hze : z.im ≤ (2 * π)⁻¹ * Real.exp (2 * π * z.im) := by
      have h1 := Real.add_one_le_exp (2 * π * z.im)
      have h2 : 2 * π * z.im ≤ Real.exp (2 * π * z.im) := by linarith
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)
      have hcancel : (2 * π)⁻¹ * (2 * π * z.im) = z.im := by field_simp
      linarith
    have hz_exp : ‖z‖ ≤ (2 * (2 * π)⁻¹ + 1) * Real.exp (2 * π * z.im) := by
      have : ‖z‖ ≤ 1 + z.im := hz_le
      nlinarith
    have hcoeff : 0 ≤ (12 / π) * (C2 + 720) := by positivity
    calc 12 / π * ‖z‖ * ‖phiM2 w‖
        ≤ 12 / π * ((2 * (2 * π)⁻¹ + 1) * Real.exp (2 * π * z.im)) * (C2 + 720) := by gcongr
      _ = ((12 / π) * (C2 + 720) * 2 * (2 * π)⁻¹ + (12 / π) * (C2 + 720)) *
            Real.exp (2 * π * z.im) := by ring
  have hterm3 : ‖(36 / (π : ℂ) ^ 2) * phiM4 w‖ ≤ (36 / π ^ 2) * C4 * Real.exp (2 * π * z.im) := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    calc 36 / π ^ 2 * ‖phiM4 w‖ ≤ 36 / π ^ 2 * (C4 * Real.exp (2 * π * z.im)) := by gcongr
      _ = (36 / π ^ 2) * C4 * Real.exp (2 * π * z.im) := by ring
  have htri1 := norm_sub_le (z ^ 2 * phi0 w - (12 * I / π) * z * phiM2 w)
    ((36 / (π : ℂ) ^ 2) * phiM4 w)
  have htri2 := norm_sub_le (z ^ 2 * phi0 w) ((12 * I / π) * z * phiM2 w)
  simp only [C]
  linarith

/-- Exact Laplace integral representation of `a(x)` for `‖x‖ > √2`. -/
theorem a_eq_laplace {x : E8} (hx : Real.sqrt 2 < ‖x‖) :
    a x = 4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ),
        (-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) *
          Real.exp (-π * ‖x‖ ^ 2 * t) := by
  have hx2 : 2 < ‖x‖ ^ 2 := by
    have h1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : Real.sqrt 2 ^ 2 < ‖x‖ ^ 2 := by gcongr
    linarith
  have hgap : 0 < π * (‖x‖ ^ 2 - 2) := mul_pos Real.pi_pos (by linarith)
  obtain ⟨C0, hC0, hphi0⟩ := exists_bound_phi0_of_half_le
  obtain ⟨C3, hC3, ha3⟩ := exists_bound_aKernel3_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hint_a3 : IntegrableOn (fun t : ℝ =>
      aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ =>
          aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) (Set.Ioc 0 1) :=
        (aKernel3_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine (integrableOn_const (C := C0) (hs := measure_Ioc_lt_top.ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
        have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        push_cast; field_simp; simp [Complex.I_sq]
      have hpos : 0 < (I * ((t⁻¹ : ℝ) : ℂ)).im := by simpa using inv_pos.mpr ht0
      have hw_half : 1 / 2 ≤ (⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩ : ℍ).im := by
        have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp; linarith
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have he1 : Real.exp (-π * ‖x‖ ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * ‖x‖ ^ 2 * t := by positivity
        linarith
      unfold aKernel3 phi0C
      rw [hinv, ofComplex_eq_mk_of_im_pos hpos, norm_mul, norm_pow]
      have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg ht0.le]; exact ht.2
      have hb := hphi0 ⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩ hw_half
      have he2 : Real.exp (-2 * π * (⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩ : ℍ).im) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have him : (⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩ : ℍ).im = t⁻¹ := by simp
        rw [him]
        have hnn : 0 ≤ 2 * π * t⁻¹ := by positivity
        linarith
      calc ‖I * (t : ℂ)‖ ^ 2 * ‖phi0 ⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
          ≤ 1 ^ 2 * (C0 * 1) * 1 := by
            have hb' : ‖phi0 ⟨I * ((t⁻¹ : ℝ) : ℂ), hpos⟩‖ ≤ C0 * 1 := by nlinarith
            gcongr
        _ = C0 := by ring
    · have hcont : ContinuousOn (fun t : ℝ =>
          aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) (Set.Ioi 1) :=
        (aKernel3_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine ((integrableOn_exp_mul_Ioi (a := -(π * (‖x‖ ^ 2 - 2)))
        (by linarith) 1).const_mul C3).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have hb := ha3 (I * (t : ℂ)) (by simp) (by simp; linarith [ht.out])
      simp only [Complex.I_mul_im, Complex.ofReal_re] at hb
      calc ‖aKernel3 (I * (t : ℂ))‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
          ≤ (C3 * Real.exp (2 * π * t)) * Real.exp (-π * ‖x‖ ^ 2 * t) := by gcongr
        _ = C3 * Real.exp (-(π * (‖x‖ ^ 2 - 2)) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))))
      Filter.atTop (nhds (a x : ℂ)) := by
    have h4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_aKernel4_Ioi ‖x‖)
    rw [a_apply x]
    exact (tendsto_const_nhds.add (h4.const_mul 2)).const_mul I
  have htop_lim : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := 2 * C3) hgap)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))‖ ≤
        (2 * C3 * Real.exp (-(π * (‖x‖ ^ 2 - 2)) * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)).re = -π * ‖x‖ ^ 2 * T := by
        have : π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I) =
            ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (-(T : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have hE : ‖cexp (-π * I * (‖x‖ ^ 2 : ℂ))‖ = 1 := by
        rw [show -π * I * (‖x‖ ^ 2 : ℂ) = ((-(π * ‖x‖ ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hb1 := ha3 ((u : ℂ) + (T : ℂ) * I)
        (by simp [abs_of_pos hu.1, hu.2]) (by simp; linarith)
      have hb2 := ha3 ((u : ℂ) - 1 + (T : ℂ) * I)
        (by simp [abs_of_nonpos (show u - 1 ≤ 0 by linarith [hu.2])]; linarith [hu.1])
        (by simp; linarith)
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
        add_zero, sub_zero, zero_add] at hb1 hb2
      have htri := norm_sub_le (aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)))
        (aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I))
      rw [norm_mul, hE, mul_one] at htri
      calc ‖aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
              aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)‖ * Real.exp (-π * ‖x‖ ^ 2 * T)
          ≤ (2 * C3 * Real.exp (2 * π * T)) * Real.exp (-π * ‖x‖ ^ 2 * T) := by
            have hle : ‖aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
                aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)‖ ≤ 2 * C3 * Real.exp (2 * π * T) := by
              linarith
            gcongr
        _ = 2 * C3 * Real.exp (-(π * (‖x‖ ^ 2 - 2)) * T) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simpa using hbound
  have hIoc_lim : Filter.Tendsto (fun T : ℝ =>
      ∫ t in Set.Ioc (0 : ℝ) T,
        aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ),
        aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))) := by
    have h := tendsto_intervalIntegral_Ioi_right (0 : ℝ) hint_a3
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact intervalIntegral.integral_of_le hT.le
  have hRHS := (hIoc_lim.const_mul (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2)).add htop_lim
  have hEv : (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          (∫ t in Set.Ioc (0 : ℝ) T,
            aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
        I * (∫ u in (0 : ℝ)..1,
          (aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
            aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    exact a_contour_at_T ‖x‖ hT
  have hC_eq := tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)
  rw [add_zero] at hC_eq
  have hre_eq := congrArg Complex.re hC_eq
  rw [Complex.ofReal_re] at hre_eq
  have hfac_re : (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ),
        aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re =
      4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 *
        (∫ t in Set.Ioi (0 : ℝ),
          aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re := by
    have : (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) =
        ((4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [hfac_re] at hre_eq
  have hcomm := Complex.reCLM.integral_comp_comm hint_a3
  change (∫ t in Set.Ioi (0 : ℝ),
      (aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re) =
      (∫ t in Set.Ioi (0 : ℝ),
        aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re at hcomm
  rw [hre_eq, ← hcomm]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hinv : -1 / (I * (t : ℂ)) = I * (t⁻¹ : ℂ) := by field_simp; simp [Complex.I_sq]
  have hexp : cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) =
      ((Real.exp (-π * ‖x‖ ^ 2 * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hsq : (I * (t : ℂ)) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  unfold aKernel3 phi0C
  rw [hinv, hsq, hexp, show ((-(t ^ 2) : ℝ) : ℂ) * phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ))) *
      ((Real.exp (-π * ‖x‖ ^ 2 * t) : ℝ) : ℂ) =
      (((-(t ^ 2) * Real.exp (-π * ‖x‖ ^ 2 * t) : ℝ) : ℂ)) *
        phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ))) by push_cast; ring,
    Complex.re_ofReal_mul]
  ring

/-- Exact Laplace integral representation of `b(x)` for `‖x‖ > √2`. -/
theorem b_eq_laplace {x : E8} (hx : Real.sqrt 2 < ‖x‖) :
    b x = 4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ),
        (psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re *
          Real.exp (-π * ‖x‖ ^ 2 * t) := by
  have hx2 : 2 < ‖x‖ ^ 2 := by
    have h1 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : Real.sqrt 2 ^ 2 < ‖x‖ ^ 2 := by gcongr
    linarith
  have hgap : 0 < π * (‖x‖ ^ 2 - 2) := mul_pos Real.pi_pos (by linarith)
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  obtain ⟨CS, hCS, hpsiS⟩ := exists_bound_psiS_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hint_psiS : IntegrableOn (fun t : ℝ =>
      psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ =>
          psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) (Set.Ioc 0 1) :=
        (psiSC_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine (integrableOn_const (C := CI) (hs := measure_Ioc_lt_top.ne)).mono'
        (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hpos : 0 < t := ht.1
      set z : ℍ := imPt t hpos
      have hS : ModularGroup.S • z = imPt t⁻¹ (inv_pos.mpr hpos) := by
        apply UpperHalfPlane.ext
        simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        push_cast; field_simp; simp [Complex.I_sq]
      have hEq : psiS z = ((t ^ 2 : ℝ) : ℂ) * psiI (imPt t⁻¹ (inv_pos.mpr hpos)) := by
        have h := z_sq_mul_psiI_S_smul z
        rw [hS] at h
        have hz2 : (z : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
          simp only [z, coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [hz2] at h; push_cast at h ⊢; linear_combination h
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have he1 : Real.exp (-π * ‖x‖ ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * ‖x‖ ^ 2 * t := by positivity
        linarith
      unfold psiSC
      rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
      change ‖psiS z‖ * Real.exp (-π * ‖x‖ ^ 2 * t) ≤ CI
      rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
      have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr hpos)).im := by
        have : 1 ≤ t⁻¹ := (one_le_inv₀ hpos).mpr ht.2; simp [imPt]; linarith
      have hb := hpsiI (imPt t⁻¹ (inv_pos.mpr hpos)) hw_half
      have he2 : Real.exp (-π * (imPt t⁻¹ (inv_pos.mpr hpos)).im) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        rw [imPt_im]
        have hnn : 0 ≤ π * t⁻¹ := by positivity
        linarith
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      calc t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr hpos))‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
          ≤ 1 * (CI * 1) * 1 := by
            have hb' : ‖psiI (imPt t⁻¹ (inv_pos.mpr hpos))‖ ≤ CI * 1 := by nlinarith
            gcongr
        _ = CI := by ring
    · have hcont : ContinuousOn (fun t : ℝ =>
          psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) (Set.Ioi 1) :=
        (psiSC_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine ((integrableOn_exp_mul_Ioi (a := -(π * (‖x‖ ^ 2 - 2)))
        (by linarith) 1).const_mul CS).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)).re = -π * ‖x‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ) = ((-π * ‖x‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      unfold psiSC
      rw [ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
      have hb := hpsiS (imPt t hpos) (by simp [imPt]; linarith [ht.out])
      simp only [imPt] at hb
      calc ‖psiS ⟨I * (t : ℂ), _⟩‖ * Real.exp (-π * ‖x‖ ^ 2 * t)
          ≤ (CS * Real.exp (2 * π * t)) * Real.exp (-π * ‖x‖ ^ 2 * t) := by
            have hb' : ‖psiS ⟨I * (t : ℂ), by simpa using hpos⟩‖ ≤ CS * Real.exp (2 * π * t) := by
              simpa using hb
            gcongr
        _ = CS * Real.exp (-(π * (‖x‖ ^ 2 - 2)) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))))
      Filter.atTop (nhds (b x : ℂ)) := by
    have h4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_psiIC_Ioi ‖x‖)
    rw [b_apply x]
    exact (tendsto_const_nhds.add (h4.const_mul 2)).const_mul I
  have htop_lim : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          psiSC ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := 2 * CS) hgap)
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
          psiSC ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))‖ ≤
        (2 * CS * Real.exp (-(π * (‖x‖ ^ 2 - 2)) * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)).re = -π * ‖x‖ ^ 2 * T := by
        have : π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I) =
            ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (-(T : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have hE : ‖cexp (-π * I * (‖x‖ ^ 2 : ℂ))‖ = 1 := by
        rw [show -π * I * (‖x‖ ^ 2 : ℂ) = ((-(π * ‖x‖ ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hz1 : 0 < ((u : ℂ) + (T : ℂ) * I).im := by simpa using hT0
      have hz2 : 0 < ((u : ℂ) - 1 + (T : ℂ) * I).im := by simpa using hT0
      have hb1 : ‖psiSC ((u : ℂ) + (T : ℂ) * I)‖ ≤ CS * Real.exp (2 * π * T) := by
        unfold psiSC; rw [ofComplex_eq_mk_of_im_pos hz1]
        simpa using hpsiS ⟨(u : ℂ) + (T : ℂ) * I, hz1⟩ (by simp; linarith)
      have hb2 : ‖psiSC ((u : ℂ) - 1 + (T : ℂ) * I)‖ ≤ CS * Real.exp (2 * π * T) := by
        unfold psiSC; rw [ofComplex_eq_mk_of_im_pos hz2]
        simpa using hpsiS ⟨(u : ℂ) - 1 + (T : ℂ) * I, hz2⟩ (by simp; linarith)
      have htri := norm_sub_le (psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)))
        (psiSC ((u : ℂ) - 1 + (T : ℂ) * I))
      rw [norm_mul, hE, mul_one] at htri
      calc ‖psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
              psiSC ((u : ℂ) - 1 + (T : ℂ) * I)‖ * Real.exp (-π * ‖x‖ ^ 2 * T)
          ≤ (2 * CS * Real.exp (2 * π * T)) * Real.exp (-π * ‖x‖ ^ 2 * T) := by
            have hle : ‖psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
                psiSC ((u : ℂ) - 1 + (T : ℂ) * I)‖ ≤ 2 * CS * Real.exp (2 * π * T) := by linarith
            gcongr
        _ = 2 * CS * Real.exp (-(π * (‖x‖ ^ 2 - 2)) * T) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    simpa using hbound
  have hIoc_lim : Filter.Tendsto (fun T : ℝ =>
      ∫ t in Set.Ioc (0 : ℝ) T,
        psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ),
        psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)))) := by
    have h := tendsto_intervalIntegral_Ioi_right (0 : ℝ) hint_psiS
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact intervalIntegral.integral_of_le hT.le
  have hRHS := (hIoc_lim.const_mul (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2)).add htop_lim
  have hEv : (fun T : ℝ =>
      I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖x‖ ^ 2 : ℂ))) +
           (∫ α in Set.Ioc (0 : ℝ) (π / 2),
              psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖x‖ ^ 2 : ℂ))) -
           2 * (∫ t in Set.Ioc (0 : ℝ) 1,
              (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
           2 * (∫ t in (1 : ℝ)..T,
              (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          (∫ t in Set.Ioc (0 : ℝ) T,
            psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))) +
        I * (∫ u in (0 : ℝ)..1,
          (psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖x‖ ^ 2 : ℂ)) -
            psiSC ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖x‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    exact b_contour_at_T ‖x‖ hT
  have hC_eq := tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)
  rw [add_zero] at hC_eq
  have hre_eq := congrArg Complex.re hC_eq
  rw [Complex.ofReal_re] at hre_eq
  have hfac_re : (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ),
        psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re =
      4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 *
        (∫ t in Set.Ioi (0 : ℝ),
          psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re := by
    have : (4 * ((Real.sin (π * ‖x‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) =
        ((4 * Real.sin (π * ‖x‖ ^ 2 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [hfac_re] at hre_eq
  have hcomm := Complex.reCLM.integral_comp_comm hint_psiS
  change (∫ t in Set.Ioi (0 : ℝ),
      (psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re) =
      (∫ t in Set.Ioi (0 : ℝ),
        psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ))).re at hcomm
  rw [hre_eq, ← hcomm]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hexp : cexp (π * I * (I * (t : ℂ)) * (‖x‖ ^ 2 : ℂ)) =
      ((Real.exp (-π * ‖x‖ ^ 2 * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  unfold psiSC
  rw [hexp, mul_comm, Complex.re_ofReal_mul, mul_comm]

/-- Vanishing of `a(x)` on all spheres `‖x‖ = √(2n)` for `n ≥ 2`. -/
theorem a_eq_zero_of_norm_sq_eq_two_mul {x : E8} {n : ℕ} (hn : 2 ≤ n)
    (hx : ‖x‖ ^ 2 = 2 * (n : ℝ)) : a x = 0 := by
  have hsqrt : Real.sqrt 2 < ‖x‖ := by
    have hn2 : (2 : ℝ) < ‖x‖ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]
  rw [a_eq_laplace hsqrt, hx,
    show π * (2 * (n : ℝ)) / 2 = (n : ℝ) * π by ring, Real.sin_nat_mul_pi]
  ring

/-- Vanishing of `b(x)` on all spheres `‖x‖ = √(2n)` for `n ≥ 2`. -/
theorem b_eq_zero_of_norm_sq_eq_two_mul {x : E8} {n : ℕ} (hn : 2 ≤ n)
    (hx : ‖x‖ ^ 2 = 2 * (n : ℝ)) : b x = 0 := by
  have hsqrt : Real.sqrt 2 < ‖x‖ := by
    have hn2 : (2 : ℝ) < ‖x‖ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]
  rw [b_eq_laplace hsqrt, hx,
    show π * (2 * (n : ℝ)) / 2 = (n : ℝ) * π by ring, Real.sin_nat_mul_pi]
  ring

private lemma hasDerivAt_zero_of_sin_sq_mul_bounded {f L : ℝ → ℝ} {r₀ : ℝ} {n : ℕ}
    (hr0 : r₀ ^ 2 = 2 * (n : ℝ))
    (hEq : ∀ᶠ r in nhds r₀, f r = 4 * Real.sin (π * r ^ 2 / 2) ^ 2 * L r)
    (hB : ∃ M : ℝ, ∀ᶠ r in nhds r₀, |L r| ≤ M) : HasDerivAt f 0 r₀ := by
  have hsin0 : Real.sin (π * r₀ ^ 2 / 2) = 0 := by
    rw [hr0, show π * (2 * (n : ℝ)) / 2 = (n : ℝ) * π by ring, Real.sin_nat_mul_pi]
  have hf0 : f r₀ = 0 := by
    have h := hEq.self_of_nhds
    rw [h, hsin0]; ring
  have hd_sin : HasDerivAt (fun r : ℝ => Real.sin (π * r ^ 2 / 2))
      (Real.cos (π * r₀ ^ 2 / 2) * (π * r₀)) r₀ := by
    have hpoly : HasDerivAt (fun r : ℝ => π * r ^ 2 / 2) (π * r₀) r₀ := by
      have h := (((hasDerivAt_pow 2 r₀).const_mul π).div_const 2)
      convert h using 1; ring
    exact (Real.hasDerivAt_sin (π * r₀ ^ 2 / 2)).comp r₀ hpoly
  have hd_sq : HasDerivAt (fun r : ℝ => 4 * Real.sin (π * r ^ 2 / 2) ^ 2) 0 r₀ := by
    have h := (hd_sin.pow 2).const_mul 4
    rw [hsin0] at h
    convert h using 1; ring
  have ho_sq : (fun r : ℝ => 4 * Real.sin (π * r ^ 2 / 2) ^ 2) =o[nhds r₀] fun r => r - r₀ := by
    simpa [hsin0] using hasDerivAt_iff_isLittleO.mp hd_sq
  obtain ⟨M, hM⟩ := hB
  have hO_L : L =O[nhds r₀] (fun _ : ℝ => (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨max M 0, ?_⟩
    filter_upwards [hM] with r hr
    rw [Real.norm_eq_abs, norm_one, mul_one]
    exact hr.trans (le_max_left M 0)
  have ho_f : (fun r : ℝ => f r - f r₀ - (r - r₀) • (0 : ℝ)) =o[nhds r₀] fun r => r - r₀ := by
    have hprod := ho_sq.mul_isBigO hO_L
    simp only [mul_one] at hprod
    refine hprod.congr' ?_ (Filter.Eventually.of_forall fun _ => rfl)
    filter_upwards [hEq] with r hr
    simp [hf0, hr]
  exact hasDerivAt_iff_isLittleO.mpr ho_f

/-- Double zero of `a` (vanishing radial derivative) at `r₀ = √(2n)` for `n ≥ 2`. -/
theorem hasDerivAt_radial_a_eq_zero {e : E8} (he : ‖e‖ = 1) {r₀ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hr0_pos : 0 < r₀) (hr0 : r₀ ^ 2 = 2 * (n : ℝ)) :
    HasDerivAt (fun r : ℝ => a (r • e)) 0 r₀ := by
  let L : ℝ → ℝ := fun r => ∫ t in Set.Ioi (0 : ℝ),
    (-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) *
      Real.exp (-π * r ^ 2 * t)
  have hr0_gt : Real.sqrt 3 < r₀ := by
    have h3 : 3 < r₀ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hnbhd : Set.Ioi (Real.sqrt 3) ∈ nhds r₀ := isOpen_Ioi.mem_nhds hr0_gt
  have hEq : ∀ᶠ r in nhds r₀, a (r • e) = 4 * Real.sin (π * r ^ 2 / 2) ^ 2 * L r := by
    filter_upwards [hnbhd] with r (hr : Real.sqrt 3 < r)
    have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hr
    have hnorm : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one]
    have hgt2 : Real.sqrt 2 < ‖r • e‖ := by
      rw [hnorm]; exact lt_trans (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hr
    simpa [L, hnorm] using a_eq_laplace hgt2
  obtain ⟨C0, hC0, hphi0⟩ := exists_bound_phi0_of_half_le
  obtain ⟨C3, hC3, ha3⟩ := exists_bound_aKernel3_of_half_le
  refine hasDerivAt_zero_of_sin_sq_mul_bounded hr0 hEq ⟨C0 + C3 * (∫ t in Set.Ioi (1 : ℝ),
    Real.exp (-π * t)), ?_⟩
  filter_upwards [hnbhd] with r (hr : Real.sqrt 3 < r)
  have hr2 : 3 < r ^ 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hdom : IntegrableOn (fun t : ℝ =>
      if t ≤ 1 then C0 else C3 * Real.exp (-π * t)) (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_const (C := C0) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht => by simp [ht.2]) measurableSet_Ioc
    · exact IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) 1).const_mul C3)
        (fun t (ht : t ∈ Set.Ioi 1) => by simp [not_le.mpr ht]) measurableSet_Ioi
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) *
          Real.exp (-π * r ^ 2 * t)‖ ≤
        if t ≤ 1 then C0 else C3 * Real.exp (-π * t) := by
    intro t (ht : 0 < t)
    by_cases h1 : t ≤ 1
    · simp only [h1, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg t),
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      have hpos : 0 < t⁻¹ := inv_pos.mpr ht
      have hw_half : 1 / 2 ≤ (imPt t⁻¹ hpos).im := by
        have : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr h1; simp [imPt]; linarith
      have hb := hphi0 (imPt t⁻¹ hpos) hw_half
      have hre_le : |(phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re| ≤ C0 := by
        rw [← Complex.ofReal_inv, ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
        have h1' := Complex.abs_re_le_norm (phi0 (imPt t⁻¹ hpos))
        have he1 : Real.exp (-2 * π * (imPt t⁻¹ hpos).im) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          rw [imPt_im]
          have hnn : 0 ≤ 2 * π * t⁻¹ := by positivity
          linarith
        have : C0 * Real.exp (-2 * π * (imPt t⁻¹ hpos).im) ≤ C0 := by nlinarith
        exact h1'.trans (hb.trans this)
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have he2 : Real.exp (-π * r ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * r ^ 2 * t := by positivity
        linarith
      calc t ^ 2 * |(phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re| *
              Real.exp (-π * r ^ 2 * t)
          ≤ 1 * C0 * 1 := by gcongr
        _ = C0 := by ring
    · simp only [h1, ↓reduceIte]
      have ht1 : 1 < t := lt_of_not_ge h1
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hinv : -1 / (I * (t : ℂ)) = I * (t⁻¹ : ℂ) := by field_simp; simp [Complex.I_sq]
      have hsq : (I * (t : ℂ)) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      have ha3_re : (aKernel3 (I * (t : ℂ))).re =
          -(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re := by
        unfold aKernel3 phi0C
        rw [hinv, hsq, Complex.re_ofReal_mul]
      rw [← ha3_re, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hb := ha3 (I * (t : ℂ)) (by simp) (by simp; linarith)
      simp only [Complex.I_mul_im, Complex.ofReal_re] at hb
      have hre_le := (Complex.abs_re_le_norm (aKernel3 (I * (t : ℂ)))).trans hb
      calc |(aKernel3 (I * (t : ℂ))).re| * Real.exp (-π * r ^ 2 * t)
          ≤ (C3 * Real.exp (2 * π * t)) * Real.exp (-π * r ^ 2 * t) := by gcongr
        _ = C3 * Real.exp (-(π * (r ^ 2 - 2)) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C3 * Real.exp (-π * t) := by
            gcongr; nlinarith [Real.pi_pos]
  have hint_L : IntegrableOn (fun t : ℝ =>
      (-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) *
        Real.exp (-π * r ^ 2 * t)) (Set.Ioi 0) volume := by
    have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    have hcont : ContinuousOn (fun t : ℝ =>
        (aKernel3 (I * (t : ℂ))).re * Real.exp (-π * r ^ 2 * t)) (Set.Ioi 0) :=
      (Complex.continuous_re.comp_continuousOn (aKernel3_diff.continuousOn.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using ht))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hmeas : AEStronglyMeasurable (fun t : ℝ =>
        (-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) *
          Real.exp (-π * r ^ 2 * t)) (volume.restrict (Set.Ioi 0)) := by
      refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hinv : -1 / (I * (t : ℂ)) = I * (t⁻¹ : ℂ) := by field_simp; simp [Complex.I_sq]
      have hsq : (I * (t : ℂ)) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
        push_cast; ring_nf; simp only [Complex.I_sq]; ring
      unfold aKernel3 phi0C
      rw [hinv, hsq, Complex.re_ofReal_mul]
    exact hdom.mono' hmeas
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt t ht)
  have hL_le : |L r| ≤ ∫ t in Set.Ioi (0 : ℝ), if t ≤ 1 then C0 else C3 * Real.exp (-π * t) := by
    rw [← Real.norm_eq_abs]
    calc ‖L r‖ ≤ ∫ t in Set.Ioi (0 : ℝ),
            ‖(-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) *
              Real.exp (-π * r ^ 2 * t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), if t ≤ 1 then C0 else C3 * Real.exp (-π * t) :=
          setIntegral_mono_on hint_L.norm hdom measurableSet_Ioi hpt
  have hdom_eval : (∫ t in Set.Ioi (0 : ℝ), if t ≤ 1 then C0 else C3 * Real.exp (-π * t)) =
      C0 + C3 * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-π * t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union
        (Set.disjoint_left.mpr fun t (ht1 : t ∈ Set.Ioc 0 1) (ht2 : t ∈ Set.Ioi 1) =>
          not_lt_of_ge ht1.2 ht2)
        measurableSet_Ioi
        (IntegrableOn.congr_fun (integrableOn_const (C := C0) (hs := measure_Ioc_lt_top.ne))
          (fun t (ht : t ∈ Set.Ioc 0 1) => by simp [ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) 1).const_mul C3)
          (fun t (ht : t ∈ Set.Ioi 1) => by simp [not_le.mpr ht]) measurableSet_Ioi)]
    have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, if t ≤ 1 then C0 else C3 * Real.exp (-π * t)) = C0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => C0) (fun t ht => by simp [ht.2]),
        setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
    have h2 : (∫ t in Set.Ioi (1 : ℝ), if t ≤ 1 then C0 else C3 * Real.exp (-π * t)) =
        C3 * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-π * t) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => C3 * Real.exp (-π * t))
          (fun t (ht : t ∈ Set.Ioi 1) => by simp [not_le.mpr ht]),
        integral_const_mul]
    rw [h1, h2]
  linarith

/-- Double zero of `b` (vanishing radial derivative) at `r₀ = √(2n)` for `n ≥ 2`. -/
theorem hasDerivAt_radial_b_eq_zero {e : E8} (he : ‖e‖ = 1) {r₀ : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hr0_pos : 0 < r₀) (hr0 : r₀ ^ 2 = 2 * (n : ℝ)) :
    HasDerivAt (fun r : ℝ => b (r • e)) 0 r₀ := by
  let L : ℝ → ℝ := fun r => ∫ t in Set.Ioi (0 : ℝ),
    (psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re * Real.exp (-π * r ^ 2 * t)
  have hr0_gt : Real.sqrt 3 < r₀ := by
    have h3 : 3 < r₀ ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hnbhd : Set.Ioi (Real.sqrt 3) ∈ nhds r₀ := isOpen_Ioi.mem_nhds hr0_gt
  have hEq : ∀ᶠ r in nhds r₀, b (r • e) = 4 * Real.sin (π * r ^ 2 / 2) ^ 2 * L r := by
    filter_upwards [hnbhd] with r (hr : Real.sqrt 3 < r)
    have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hr
    have hnorm : ‖r • e‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one]
    have hgt2 : Real.sqrt 2 < ‖r • e‖ := by
      rw [hnorm]; exact lt_trans (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hr
    simpa [L, hnorm] using b_eq_laplace hgt2
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  obtain ⟨CS, hCS, hpsiS⟩ := exists_bound_psiS_of_half_le
  refine hasDerivAt_zero_of_sin_sq_mul_bounded hr0 hEq ⟨CI + CS * (∫ t in Set.Ioi (1 : ℝ),
    Real.exp (-π * t)), ?_⟩
  filter_upwards [hnbhd] with r (hr : Real.sqrt 3 < r)
  have hr2 : 3 < r ^ 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hdom : IntegrableOn (fun t : ℝ =>
      if t ≤ 1 then CI else CS * Real.exp (-π * t)) (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_const (C := CI) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht => by simp [ht.2]) measurableSet_Ioc
    · exact IntegrableOn.congr_fun
        ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) 1).const_mul CS)
        (fun t (ht : t ∈ Set.Ioi 1) => by simp [not_le.mpr ht]) measurableSet_Ioi
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re * Real.exp (-π * r ^ 2 * t)‖ ≤
        if t ≤ 1 then CI else CS * Real.exp (-π * t) := by
    intro t (ht : 0 < t)
    by_cases h1 : t ≤ 1
    · simp only [h1, ↓reduceIte]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      set z : ℍ := imPt t ht
      have hS : ModularGroup.S • z = imPt t⁻¹ (inv_pos.mpr ht) := by
        apply UpperHalfPlane.ext
        simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast; field_simp; simp [Complex.I_sq]
      have hEq' : psiS z = ((t ^ 2 : ℝ) : ℂ) * psiI (imPt t⁻¹ (inv_pos.mpr ht)) := by
        have h := z_sq_mul_psiI_S_smul z
        rw [hS] at h
        have hz2 : (z : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
          simp only [z, coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [hz2] at h; push_cast at h ⊢; linear_combination h
      have hre_le : |(psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re| ≤ CI := by
        rw [ofComplex_eq_mk_of_im_pos (by simpa using ht)]
        have h1' : |(psiS z).re| ≤ t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr ht))‖ := by
          calc |(psiS z).re| ≤ ‖psiS z‖ := Complex.abs_re_le_norm _
            _ = t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr ht))‖ := by
                rw [hEq', norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
        have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr ht)).im := by
          have : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr h1; simp [imPt]; linarith
        have hb := hpsiI (imPt t⁻¹ (inv_pos.mpr ht)) hw_half
        have he1 : Real.exp (-π * (imPt t⁻¹ (inv_pos.mpr ht)).im) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          rw [imPt_im]
          have hnn : 0 ≤ π * t⁻¹ := by positivity
          linarith
        have ht2 : t ^ 2 ≤ 1 := by nlinarith
        have h2' : ‖psiI (imPt t⁻¹ (inv_pos.mpr ht))‖ ≤ CI := by nlinarith
        calc |(psiS z).re| ≤ t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr ht))‖ := h1'
          _ ≤ 1 * CI := by gcongr
          _ = CI := one_mul _
      have he2 : Real.exp (-π * r ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * r ^ 2 * t := by positivity
        linarith
      calc |(psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re| * Real.exp (-π * r ^ 2 * t)
          ≤ CI * 1 := by gcongr
        _ = CI := mul_one _
    · simp only [h1, ↓reduceIte]
      have ht1 : 1 < t := lt_of_not_ge h1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
        ofComplex_eq_mk_of_im_pos (by simpa using ht)]
      have hb := hpsiS (imPt t ht) (by simp [imPt]; linarith)
      simp only [imPt] at hb
      have hre_le : |(psiS ⟨I * (t : ℂ), by simpa using ht⟩).re| ≤ CS * Real.exp (2 * π * t) :=
        (Complex.abs_re_le_norm _).trans (by simpa using hb)
      calc |(psiS ⟨I * (t : ℂ), _⟩).re| * Real.exp (-π * r ^ 2 * t)
          ≤ (CS * Real.exp (2 * π * t)) * Real.exp (-π * r ^ 2 * t) := by gcongr
        _ = CS * Real.exp (-(π * (r ^ 2 - 2)) * t) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ CS * Real.exp (-π * t) := by gcongr; nlinarith [Real.pi_pos]
  have hint_L : IntegrableOn (fun t : ℝ =>
      (psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re * Real.exp (-π * r ^ 2 * t))
      (Set.Ioi 0) volume := by
    have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    have hcont : ContinuousOn (fun t : ℝ =>
        (psiSC (I * (t : ℂ))).re * Real.exp (-π * r ^ 2 * t)) (Set.Ioi 0) :=
      (Complex.continuous_re.comp_continuousOn (psiSC_diff.continuousOn.comp hIt.continuousOn
        (fun t ht => by simpa [upperHalfPlaneSet] using ht))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt t ht)
  have hL_le : |L r| ≤ ∫ t in Set.Ioi (0 : ℝ), if t ≤ 1 then CI else CS * Real.exp (-π * t) := by
    rw [← Real.norm_eq_abs]
    calc ‖L r‖ ≤ ∫ t in Set.Ioi (0 : ℝ),
            ‖(psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re *
              Real.exp (-π * r ^ 2 * t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), if t ≤ 1 then CI else CS * Real.exp (-π * t) :=
          setIntegral_mono_on hint_L.norm hdom measurableSet_Ioi hpt
  have hdom_eval : (∫ t in Set.Ioi (0 : ℝ), if t ≤ 1 then CI else CS * Real.exp (-π * t)) =
      CI + CS * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-π * t) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union
        (Set.disjoint_left.mpr fun t (ht1 : t ∈ Set.Ioc 0 1) (ht2 : t ∈ Set.Ioi 1) =>
          not_lt_of_ge ht1.2 ht2)
        measurableSet_Ioi
        (IntegrableOn.congr_fun (integrableOn_const (C := CI) (hs := measure_Ioc_lt_top.ne))
          (fun t (ht : t ∈ Set.Ioc 0 1) => by simp [ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) 1).const_mul CS)
          (fun t (ht : t ∈ Set.Ioi 1) => by simp [not_le.mpr ht]) measurableSet_Ioi)]
    have h1 : (∫ t in Set.Ioc (0 : ℝ) 1, if t ≤ 1 then CI else CS * Real.exp (-π * t)) = CI := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => CI) (fun t ht => by simp [ht.2]),
        setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
    have h2 : (∫ t in Set.Ioi (1 : ℝ), if t ≤ 1 then CI else CS * Real.exp (-π * t)) =
        CS * ∫ t in Set.Ioi (1 : ℝ), Real.exp (-π * t) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => CS * Real.exp (-π * t))
          (fun t (ht : t ∈ Set.Ioi 1) => by simp [not_le.mpr ht]),
        integral_const_mul]
    rw [h1, h2]
  linarith

/-! #### Viazovska's optimal Cohn–Elkies magic function `g` and Laplace formula for `ĝ` -/

/-- Viazovska's optimal Cohn–Elkies magic function in dimension 8:
`g(x) = (π / 8640) a(x) - (1 / (240 π)) b(x)`. -/
def magicFunction : 𝓢(E8, ℝ) := (π / 8640) • a - (1 / (240 * π)) • b

/-- Pointwise formula for Viazovska's magic function. -/
theorem magicFunction_apply (x : E8) :
    magicFunction x = (π / 8640) * a x - (1 / (240 * π)) * b x := by
  simp [magicFunction, smul_eq_mul]

/-- Radial symmetry of Viazovska's magic function. -/
theorem magicFunction_radial (x y : E8) (hxy : ‖x‖ = ‖y‖) :
    magicFunction x = magicFunction y := by
  simp only [magicFunction_apply, a_radial x y hxy, b_radial x y hxy]

/-- Normalization `g(0) = 1`. -/
theorem magicFunction_zero : magicFunction 0 = 1 := by
  rw [magicFunction_apply, a_zero, b_zero]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Exact Fourier transform of Viazovska's magic function:
`ĝ(ξ) = (π / 8640) a(ξ) + (1 / (240 π)) b(ξ)`. -/
theorem fourier_magicFunction (ξ : E8) :
    𝓕 (fun x : E8 => (magicFunction x : ℂ)) ξ =
      (((π / 8640) * a ξ + (1 / (240 * π)) * b ξ : ℝ) : ℂ) := by
  let aC : 𝓢(E8, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM a
  let bC : 𝓢(E8, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM b
  let gC : 𝓢(E8, ℂ) := ((π / 8640 : ℝ) : ℂ) • aC - ((1 / (240 * π) : ℝ) : ℂ) • bC
  have hg_eq : (fun x : E8 => (magicFunction x : ℂ)) = (gC : E8 → ℂ) := by
    ext x
    simp [gC, aC, bC, magicFunction_apply, SchwartzMap.postcompCLM_apply, smul_eq_mul]
  rw [hg_eq, ← SchwartzMap.fourier_coe]
  change (SchwartzMap.fourierTransformCLM ℂ
    (((π / 8640 : ℝ) : ℂ) • aC - ((1 / (240 * π) : ℝ) : ℂ) • bC)) ξ = _
  simp only [map_sub, map_smul, SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe,
    sub_apply, smul_apply, smul_eq_mul]
  have haC : (aC : E8 → ℂ) = fun x => (a x : ℂ) := by
    ext x; simp [aC, SchwartzMap.postcompCLM_apply]
  have hbC : (bC : E8 → ℂ) = fun x => (b x : ℂ) := by
    ext x; simp [bC, SchwartzMap.postcompCLM_apply]
  rw [haC, hbC, fourier_a, fourier_b]
  push_cast; ring

/-- Normalization `ĝ(0) = 1`. -/
theorem fourier_magicFunction_zero : 𝓕 (fun x : E8 => (magicFunction x : ℂ)) 0 = 1 := by
  rw [fourier_magicFunction, a_zero, b_zero]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  norm_cast
  field_simp; ring

private def ghatKernel3 (z : ℂ) : ℂ :=
  ((π / 8640 : ℝ) : ℂ) * aKernel3 z + ((1 / (240 * π) : ℝ) : ℂ) * psiSC z

private lemma exists_bound_ghatKernel3_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 1 → 1 / 2 ≤ z.im →
      ‖ghatKernel3 z‖ ≤ C * (1 + z.im) := by
  obtain ⟨C0, hC0, hphi0⟩ := exists_bound_phi0_of_half_le
  obtain ⟨C2, hC2, hphiM2⟩ := exists_bound_phiM2_sub_720_of_half_le
  obtain ⟨CD, hCD, hdiff⟩ := exists_bound_psiS_sub_phiM4_of_half_le
  let C : ℝ := (π / 8640) * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) +
    (1 / 720) * (C2 + 720) * 3 + (1 / (240 * π)) * CD
  refine ⟨C, by positivity, fun z hre him => ?_⟩
  have hz_pos : 0 < z.im := by linarith
  set w : ℍ := ⟨z, hz_pos⟩
  have hw_im : w.im = z.im := rfl
  have hexpand : ghatKernel3 z =
      ((π / 8640 : ℝ) : ℂ) * (z ^ 2 * phi0 w) - (I / 720) * z * phiM2 w +
        ((1 / (240 * π) : ℝ) : ℂ) * (psiS w - phiM4 w) := by
    unfold ghatKernel3 psiSC
    rw [aKernel3_eq_expand hz_pos, ofComplex_eq_mk_of_im_pos hz_pos]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp; ring
  rw [hexpand]
  have hz_le : ‖z‖ ≤ 1 + z.im := by
    have heq : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
    have htri := norm_add_le (z.re : ℂ) ((z.im : ℂ) * I)
    rw [← heq, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le, Complex.norm_I, mul_one] at htri
    linarith
  have hz_le3 : ‖z‖ ≤ 3 * z.im := by linarith
  have hphi0_b := hphi0 w him
  have hphiM2_b : ‖phiM2 w‖ ≤ C2 + 720 := by
    have h1 := hphiM2 w him
    have he1 : Real.exp (-π * w.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hz_pos])
    have htri := norm_add_le (phiM2 w - 720) 720
    simp only [sub_add_cancel, Complex.norm_ofNat] at htri
    nlinarith
  have hdiff_b := hdiff w him
  rw [hw_im] at hphi0_b
  have ht1 : ‖((π / 8640 : ℝ) : ℂ) * (z ^ 2 * phi0 w)‖ ≤
      (π / 8640) * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) * (1 + z.im) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_pow]
    have hp2 := pow_mul_exp_neg_le 2 (by positivity : (0 : ℝ) < 2 * π) hz_pos.le
    simp only [Nat.factorial_two, Nat.cast_ofNat] at hp2
    have h9 : ‖z‖ ^ 2 ≤ 9 * z.im ^ 2 := by
      calc ‖z‖ ^ 2 ≤ (3 * z.im) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le3 2
        _ = 9 * z.im ^ 2 := by ring
    have hz_b : ‖z‖ ^ 2 * ‖phi0 w‖ ≤ 9 * C0 * 2 * (2 * π)⁻¹ ^ 2 := by
      calc ‖z‖ ^ 2 * ‖phi0 w‖ ≤ (9 * z.im ^ 2) * (C0 * Real.exp (-2 * π * z.im)) := by gcongr
        _ = 9 * C0 * (z.im ^ 2 * Real.exp (-(2 * π) * z.im)) := by ring_nf
        _ ≤ 9 * C0 * (2 * (2 * π)⁻¹ ^ 2) := by gcongr
        _ = 9 * C0 * 2 * (2 * π)⁻¹ ^ 2 := by ring
    have h1z : (1 : ℝ) ≤ 1 + z.im := by linarith
    have hnn : 0 ≤ (π / 8640) * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) := by positivity
    calc π / 8640 * (‖z‖ ^ 2 * ‖phi0 w‖)
        ≤ π / 8640 * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) := by gcongr
      _ ≤ π / 8640 * (9 * C0 * 2 * (2 * π)⁻¹ ^ 2) * (1 + z.im) := by nlinarith
  have ht2 : ‖(I / 720) * z * phiM2 w‖ ≤ (1 / 720) * (C2 + 720) * 3 * (1 + z.im) := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have h1 : ‖z‖ ≤ 3 * (1 + z.im) := by linarith
    calc 1 / 720 * ‖z‖ * ‖phiM2 w‖ ≤ 1 / 720 * (3 * (1 + z.im)) * (C2 + 720) := by gcongr
      _ = (1 / 720) * (C2 + 720) * 3 * (1 + z.im) := by ring
  have ht3 : ‖((1 / (240 * π) : ℝ) : ℂ) * (psiS w - phiM4 w)‖ ≤
      (1 / (240 * π)) * CD * (1 + z.im) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1z : (1 : ℝ) ≤ 1 + z.im := by linarith
    have hnn : 0 ≤ (1 / (240 * π)) * CD := by positivity
    calc 1 / (240 * π) * ‖psiS w - phiM4 w‖ ≤ 1 / (240 * π) * CD := by gcongr
      _ ≤ 1 / (240 * π) * CD * (1 + z.im) := by nlinarith
  have htri1 := norm_add_le (((π / 8640 : ℝ) : ℂ) * (z ^ 2 * phi0 w) - (I / 720) * z * phiM2 w)
    (((1 / (240 * π) : ℝ) : ℂ) * (psiS w - phiM4 w))
  have htri2 := norm_sub_le (((π / 8640 : ℝ) : ℂ) * (z ^ 2 * phi0 w)) ((I / 720) * z * phiM2 w)
  simp only [C]; linarith

/-- Exact Laplace integral representation of `ĝ(ξ)` for EVERY `ξ ≠ 0` (pole cancellation removes
the `‖ξ‖ > √2` restriction!). -/
theorem fourier_magicFunction_eq_laplace {ξ : E8} (hξ : ξ ≠ 0) :
    (𝓕 (fun x : E8 => (magicFunction x : ℂ)) ξ).re =
      4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 *
        ∫ t in Set.Ioi (0 : ℝ),
          ((π / 8640) * (-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) +
            (1 / (240 * π)) * (psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re) *
            Real.exp (-π * ‖ξ‖ ^ 2 * t) := by
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hc_pos : 0 < π * ‖ξ‖ ^ 2 := by positivity
  obtain ⟨C0, hC0, hphi0⟩ := exists_bound_phi0_of_half_le
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  obtain ⟨CG, hCG, hghat⟩ := exists_bound_ghatKernel3_of_half_le
  have hIt : Continuous (fun t : ℝ => I * (t : ℂ)) := continuous_const.mul Complex.continuous_ofReal
  have hghat_diff : DifferentiableOn ℂ ghatKernel3 upperHalfPlaneSet :=
    ((differentiableOn_const _).mul aKernel3_diff).add ((differentiableOn_const _).mul psiSC_diff)
  have hint_g : IntegrableOn (fun t : ℝ =>
      ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
      (Set.Ioi 0) volume := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ =>
          ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
          (Set.Ioc 0 1) :=
        (hghat_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      refine (integrableOn_const (C := (π / 8640) * C0 + (1 / (240 * π)) * CI)
        (hs := measure_Ioc_lt_top.ne)).mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have he1 : Real.exp (-π * ‖ξ‖ ^ 2 * t) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hnn : 0 ≤ π * ‖ξ‖ ^ 2 * t := by positivity
        linarith
      have ha_le : ‖aKernel3 (I * (t : ℂ))‖ ≤ C0 := by
        have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
          push_cast; field_simp; simp [Complex.I_sq]
        have hpos : 0 < t⁻¹ := inv_pos.mpr ht0
        unfold aKernel3 phi0C
        rw [hinv, ofComplex_eq_mk_of_im_pos (by simpa using hpos), norm_mul, norm_pow]
        have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg ht0.le]; exact ht.2
        have hw_half : 1 / 2 ≤ (imPt t⁻¹ hpos).im := by
          have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith
        have hb := hphi0 (imPt t⁻¹ hpos) hw_half
        have he2 : Real.exp (-2 * π * (imPt t⁻¹ hpos).im) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          rw [imPt_im]
          have hnn : 0 ≤ 2 * π * t⁻¹ := by positivity
          linarith
        calc ‖I * (t : ℂ)‖ ^ 2 * ‖phi0 (imPt t⁻¹ hpos)‖ ≤ 1 ^ 2 * (C0 * 1) := by
              have : ‖phi0 (imPt t⁻¹ hpos)‖ ≤ C0 * 1 := by nlinarith
              gcongr
          _ = C0 := by ring
      have hb_le : ‖psiSC (I * (t : ℂ))‖ ≤ CI := by
        set z : ℍ := imPt t ht0
        have hS : ModularGroup.S • z = imPt t⁻¹ (inv_pos.mpr ht0) := by
          apply UpperHalfPlane.ext
          simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
          push_cast; field_simp; simp [Complex.I_sq]
        have hEq : psiS z = ((t ^ 2 : ℝ) : ℂ) * psiI (imPt t⁻¹ (inv_pos.mpr ht0)) := by
          have h := z_sq_mul_psiI_S_smul z
          rw [hS] at h
          have hz2 : (z : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
            simp only [z, coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [hz2] at h; push_cast at h ⊢; linear_combination h
        unfold psiSC; rw [ofComplex_eq_mk_of_im_pos (by simpa using ht0)]
        change ‖psiS z‖ ≤ CI
        rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
        have hw_half : 1 / 2 ≤ (imPt t⁻¹ (inv_pos.mpr ht0)).im := by
          have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith
        have hb := hpsiI (imPt t⁻¹ (inv_pos.mpr ht0)) hw_half
        have he2 : Real.exp (-π * (imPt t⁻¹ (inv_pos.mpr ht0)).im) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          rw [imPt_im]
          have hnn : 0 ≤ π * t⁻¹ := by positivity
          linarith
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        calc t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr ht0))‖ ≤ 1 * (CI * 1) := by
              have : ‖psiI (imPt t⁻¹ (inv_pos.mpr ht0))‖ ≤ CI * 1 := by nlinarith
              gcongr
          _ = CI := by ring
      have htri : ‖ghatKernel3 (I * (t : ℂ))‖ ≤ (π / 8640) * C0 + (1 / (240 * π)) * CI := by
        unfold ghatKernel3
        have h1 := norm_add_le (((π / 8640 : ℝ) : ℂ) * aKernel3 (I * (t : ℂ)))
          (((1 / (240 * π) : ℝ) : ℂ) * psiSC (I * (t : ℂ)))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
        have hpa : 0 ≤ π / 8640 := by positivity
        have hpb : 0 ≤ 1 / (240 * π) := by positivity
        nlinarith
      calc ‖ghatKernel3 (I * (t : ℂ))‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
          ≤ ((π / 8640) * C0 + (1 / (240 * π)) * CI) * 1 := by gcongr
        _ = (π / 8640) * C0 + (1 / (240 * π)) * CI := mul_one _
    · have hcont : ContinuousOn (fun t : ℝ =>
          ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
          (Set.Ioi 1) :=
        (hghat_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using zero_lt_one.trans ht)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul continuous_const)).continuousOn
      let M : ℝ := 2 * CG * (π * ‖ξ‖ ^ 2 / 2)⁻¹
      refine ((integrableOn_exp_mul_Ioi (a := -(π * ‖ξ‖ ^ 2 / 2))
        (by linarith) 1).const_mul M).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
        have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have hb := hghat (I * (t : ℂ)) (by simp) (by simp; linarith)
      simp only [Complex.I_mul_im, Complex.ofReal_re] at hb
      have hpe := pow_mul_exp_neg_le 1 (half_pos hc_pos) ht0.le
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
      have hsplit : Real.exp (-π * ‖ξ‖ ^ 2 * t) =
          Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1t : 1 + t ≤ 2 * t := by linarith
      calc ‖ghatKernel3 (I * (t : ℂ))‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
          ≤ (CG * (2 * t)) * (Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) *
              Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t)) := by
            rw [← hsplit]; gcongr; exact hb.trans (by gcongr)
        _ = 2 * CG * (t * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t)) *
              Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := by ring
        _ ≤ 2 * CG * (π * ‖ξ‖ ^ 2 / 2)⁻¹ * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := by gcongr
        _ = M * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * t) := rfl
  have hLHS : Filter.Tendsto (fun T : ℝ =>
      ((π / 8640 : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))))) +
      ((1 / (240 * π) : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))))))
      Filter.atTop (nhds (((π / 8640) * a ξ + (1 / (240 * π)) * b ξ : ℝ) : ℂ)) := by
    have ha4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_aKernel4_Ioi ‖ξ‖)
    have hb4 := tendsto_intervalIntegral_Ioi_right (1 : ℝ) (integrableOn_psiIC_Ioi ‖ξ‖)
    have h1 : Filter.Tendsto (fun T : ℝ =>
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
             2 * (∫ t in (1 : ℝ)..T,
                (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))))
        Filter.atTop (nhds (a ξ : ℂ)) := by
      rw [a_apply ξ]; exact (tendsto_const_nhds.add (ha4.const_mul 2)).const_mul I
    have h2 : Filter.Tendsto (fun T : ℝ =>
        I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
             (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
             2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
             2 * (∫ t in (1 : ℝ)..T,
                (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))))
        Filter.atTop (nhds (b ξ : ℂ)) := by
      rw [b_apply ξ]; exact (tendsto_const_nhds.add (hb4.const_mul 2)).const_mul I
    have hcomb := (h1.const_mul ((π / 8640 : ℝ) : ℂ)).add
      (h2.const_mul ((1 / (240 * π) : ℝ) : ℂ))
    convert hcomb using 1
    push_cast; rfl
  have htop_lim : Filter.Tendsto (fun T : ℝ =>
      I * (∫ u in (0 : ℝ)..1,
        (ghatKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M : ℝ := 4 * CG * (π * ‖ξ‖ ^ 2 / 2)⁻¹
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_mul_exp_neg_atTop (C := M) (half_pos hc_pos))
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ u in (0 : ℝ)..1,
        (ghatKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          ghatKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))‖ ≤
        (M * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T)) * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [norm_mul, Complex.norm_exp]
      have hre : (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)).re = -π * ‖ξ‖ ^ 2 * T := by
        have : π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I) =
            ((π * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (-(T : ℂ) + (u : ℂ) * I) := by
          push_cast; ring_nf; simp only [Complex.I_sq]; ring
        rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        ring
      rw [hre]
      have hE : ‖cexp (-π * I * (‖ξ‖ ^ 2 : ℂ))‖ = 1 := by
        rw [show -π * I * (‖ξ‖ ^ 2 : ℂ) = ((-(π * ‖ξ‖ ^ 2) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hb1 := hghat ((u : ℂ) + (T : ℂ) * I)
        (by simp [abs_of_pos hu.1, hu.2]) (by simp; linarith)
      have hb2 := hghat ((u : ℂ) - 1 + (T : ℂ) * I)
        (by simp [abs_of_nonpos (show u - 1 ≤ 0 by linarith [hu.2])]; linarith [hu.1])
        (by simp; linarith)
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.one_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
        add_zero, sub_zero, zero_add] at hb1 hb2
      have htri := norm_sub_le
        (ghatKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)))
        (ghatKernel3 ((u : ℂ) - 1 + (T : ℂ) * I))
      rw [norm_mul, hE, mul_one] at htri
      have hpe := pow_mul_exp_neg_le 1 (half_pos hc_pos) hT0.le
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hpe
      have hsplit : Real.exp (-π * ‖ξ‖ ^ 2 * T) =
          Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖ghatKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
              ghatKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)‖ * Real.exp (-π * ‖ξ‖ ^ 2 * T)
          ≤ (4 * CG * T) * (Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) *
              Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T)) := by
            rw [← hsplit]
            have hle : ‖ghatKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
                ghatKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)‖ ≤ 4 * CG * T := by nlinarith
            gcongr
        _ = 4 * CG * (T * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T)) *
              Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := by ring
        _ ≤ 4 * CG * (π * ‖ξ‖ ^ 2 / 2)⁻¹ * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := by gcongr
        _ = M * Real.exp (-(π * ‖ξ‖ ^ 2 / 2) * T) := rfl
    simpa using hbound
  have hIoc_lim : Filter.Tendsto (fun T : ℝ =>
      ∫ t in Set.Ioc (0 : ℝ) T,
        ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
      Filter.atTop (nhds (∫ t in Set.Ioi (0 : ℝ),
        ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))) := by
    have h := tendsto_intervalIntegral_Ioi_right (0 : ℝ) hint_g
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    exact intervalIntegral.integral_of_le hT.le
  have hRHS := (hIoc_lim.const_mul (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2)).add htop_lim
  have hEv : (fun T : ℝ =>
      ((π / 8640 : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel1 (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                aKernel2 (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (aKernel3 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (aKernel4 (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))))) +
      ((1 / (240 * π) : ℝ) : ℂ) *
        (I * ((∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma1 α) * gamma1' α * cexp (π * I * gamma1 α * (‖ξ‖ ^ 2 : ℂ))) +
              (∫ α in Set.Ioc (0 : ℝ) (π / 2),
                psiTC (gamma2 α) * gamma2' α * cexp (π * I * gamma2 α * (‖ξ‖ ^ 2 : ℂ))) -
              2 * (∫ t in Set.Ioc (0 : ℝ) 1,
                (psiSC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
              2 * (∫ t in (1 : ℝ)..T,
                (psiIC (I * (t : ℂ)) * I) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))))) =ᶠ[
      Filter.atTop]
      (fun T : ℝ =>
        4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
          (∫ t in Set.Ioc (0 : ℝ) T,
            ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
        I * (∫ u in (0 : ℝ)..1,
          (ghatKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            ghatKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)))) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with T hT
    have haT := a_contour_at_T ‖ξ‖ hT
    have hbT := b_contour_at_T ‖ξ‖ hT
    rw [haT, hbT]
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hi_aT : IntegrableOn (fun t : ℝ =>
        aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
        (Set.Ioc 0 T) volume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
      refine IntegrableOn.union ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ =>
            aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
            (Set.Ioc 0 1) :=
          (aKernel3_diff.continuousOn.comp hIt.continuousOn
            (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hIt).mul continuous_const)).continuousOn
        refine (integrableOn_const (C := C0) (hs := measure_Ioc_lt_top.ne)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        rw [norm_mul, Complex.norm_exp]
        have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
          have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre]
        have he1 : Real.exp (-π * ‖ξ‖ ^ 2 * t) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hnn : 0 ≤ π * ‖ξ‖ ^ 2 * t := by positivity
          linarith
        have hinv : -1 / (I * (t : ℂ)) = I * ((t⁻¹ : ℝ) : ℂ) := by
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
          push_cast; field_simp; simp [Complex.I_sq]
        have hpos : 0 < t⁻¹ := inv_pos.mpr ht0
        unfold aKernel3 phi0C
        rw [hinv, ofComplex_eq_mk_of_im_pos (by simpa using hpos), norm_mul, norm_pow]
        have hnt : ‖I * (t : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg ht0.le]; exact ht.2
        have hb := hphi0 (imPt t⁻¹ hpos) (by
          have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith)
        have he2 : Real.exp (-2 * π * (imPt t⁻¹ hpos).im) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          rw [imPt_im]
          have hnn : 0 ≤ 2 * π * t⁻¹ := by positivity
          linarith
        calc ‖I * (t : ℂ)‖ ^ 2 * ‖phi0 (imPt t⁻¹ hpos)‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
            ≤ 1 ^ 2 * (C0 * 1) * 1 := by
              have : ‖phi0 (imPt t⁻¹ hpos)‖ ≤ C0 * 1 := by nlinarith
              gcongr
          _ = C0 := by ring
      · exact ((aKernel3_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul
              continuous_const)).continuousOn).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    have hi_bT : IntegrableOn (fun t : ℝ =>
        psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
        (Set.Ioc 0 T) volume := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hT.le]
      refine IntegrableOn.union ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ =>
            psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)))
            (Set.Ioc 0 1) :=
          (psiSC_diff.continuousOn.comp hIt.continuousOn
            (fun t ht => by simpa [upperHalfPlaneSet] using ht.1)).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul hIt).mul continuous_const)).continuousOn
        refine (integrableOn_const (C := CI) (hs := measure_Ioc_lt_top.ne)).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < t := ht.1
        set z : ℍ := imPt t ht0
        have hS : ModularGroup.S • z = imPt t⁻¹ (inv_pos.mpr ht0) := by
          apply UpperHalfPlane.ext
          simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
          have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
          push_cast; field_simp; simp [Complex.I_sq]
        have hEq : psiS z = ((t ^ 2 : ℝ) : ℂ) * psiI (imPt t⁻¹ (inv_pos.mpr ht0)) := by
          have h := z_sq_mul_psiI_S_smul z
          rw [hS] at h
          have hz2 : (z : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
            simp only [z, coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [hz2] at h; push_cast at h ⊢; linear_combination h
        rw [norm_mul, Complex.norm_exp]
        have hre : (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)).re = -π * ‖ξ‖ ^ 2 * t := by
          have : π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ) = ((-π * ‖ξ‖ ^ 2 * t : ℝ) : ℂ) := by
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
          rw [this, Complex.ofReal_re]
        rw [hre]
        have he1 : Real.exp (-π * ‖ξ‖ ^ 2 * t) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hnn : 0 ≤ π * ‖ξ‖ ^ 2 * t := by positivity
          linarith
        unfold psiSC; rw [ofComplex_eq_mk_of_im_pos (by simpa using ht0)]
        change ‖psiS z‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t) ≤ CI
        rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg t)]
        have hb := hpsiI (imPt t⁻¹ (inv_pos.mpr ht0)) (by
          have : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht.2; simp [imPt]; linarith)
        have he2 : Real.exp (-π * (imPt t⁻¹ (inv_pos.mpr ht0)).im) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          rw [imPt_im]
          have hnn : 0 ≤ π * t⁻¹ := by positivity
          linarith
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        calc t ^ 2 * ‖psiI (imPt t⁻¹ (inv_pos.mpr ht0))‖ * Real.exp (-π * ‖ξ‖ ^ 2 * t)
            ≤ 1 * (CI * 1) * 1 := by
              have : ‖psiI (imPt t⁻¹ (inv_pos.mpr ht0))‖ ≤ CI * 1 := by nlinarith
              gcongr
          _ = CI := by ring
      · exact ((psiSC_diff.continuousOn.comp hIt.continuousOn
          (fun t ht => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le zero_lt_one ht.1)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul hIt).mul
              continuous_const)).continuousOn).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    have hcomb1 :
        ((π / 8640 : ℝ) : ℂ) * (∫ t in Set.Ioc (0 : ℝ) T,
          aKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) +
        ((1 / (240 * π) : ℝ) : ℂ) * (∫ t in Set.Ioc (0 : ℝ) T,
          psiSC (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))) =
        ∫ t in Set.Ioc (0 : ℝ) T,
          ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi_aT.const_mul _) (hi_bT.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      unfold ghatKernel3; ring
    have hi_topA : IntervalIntegrable (fun u : ℝ =>
        (aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (((aKernel3_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).mul continuousOn_const).sub
        (aKernel3_diff.continuousOn.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
          (fun u _ => by simpa [upperHalfPlaneSet] using hT0))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousOn
    have hi_topB : IntervalIntegrable (fun u : ℝ =>
        (psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
          psiSC ((u : ℂ) - 1 + (T : ℂ) * I)) *
          cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (((psiSC_diff.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun u _ => by simpa [upperHalfPlaneSet] using hT0)).mul continuousOn_const).sub
        (psiSC_diff.continuousOn.comp
          ((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousOn
          (fun u _ => by simpa [upperHalfPlaneSet] using hT0))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.add continuous_const))).continuousOn
    have hcomb2 :
        ((π / 8640 : ℝ) : ℂ) * (∫ u in (0 : ℝ)..1,
          (aKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            aKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) +
        ((1 / (240 * π) : ℝ) : ℂ) * (∫ u in (0 : ℝ)..1,
          (psiSC ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            psiSC ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I))) =
        ∫ u in (0 : ℝ)..1,
          (ghatKernel3 ((u : ℂ) + (T : ℂ) * I) * cexp (-π * I * (‖ξ‖ ^ 2 : ℂ)) -
            ghatKernel3 ((u : ℂ) - 1 + (T : ℂ) * I)) *
            cexp (π * I * (‖ξ‖ ^ 2 : ℂ) * ((u : ℂ) + (T : ℂ) * I)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi_topA.const_mul _) (hi_topB.const_mul _)]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold ghatKernel3; ring
    linear_combination (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) * hcomb1 + I * hcomb2
  have hC_eq := tendsto_nhds_unique hLHS (hRHS.congr' hEv.symm)
  rw [add_zero] at hC_eq
  rw [fourier_magicFunction]
  have hre_eq := congrArg Complex.re hC_eq
  rw [Complex.ofReal_re] at hre_eq
  have hfac_re : (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2 *
      ∫ t in Set.Ioi (0 : ℝ),
        ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re =
      4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 *
        (∫ t in Set.Ioi (0 : ℝ),
          ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re := by
    have : (4 * ((Real.sin (π * ‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) ^ 2) =
        ((4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [hfac_re] at hre_eq
  have hcomm := Complex.reCLM.integral_comp_comm hint_g
  change (∫ t in Set.Ioi (0 : ℝ),
      (ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re) =
      (∫ t in Set.Ioi (0 : ℝ),
        ghatKernel3 (I * (t : ℂ)) * cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ))).re at hcomm
  rw [Complex.ofReal_re, hre_eq, ← hcomm]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hinv : -1 / (I * (t : ℂ)) = I * (t⁻¹ : ℂ) := by field_simp; simp [Complex.I_sq]
  have hexp : cexp (π * I * (I * (t : ℂ)) * (‖ξ‖ ^ 2 : ℂ)) =
      ((Real.exp (-π * ‖ξ‖ ^ 2 * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hsq : (I * (t : ℂ)) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  unfold ghatKernel3 aKernel3 phi0C psiSC
  rw [hinv, hsq, hexp, mul_comm _ (((Real.exp (-π * ‖ξ‖ ^ 2 * t) : ℝ) : ℂ)),
    Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  ring

/-! #### Positivity on the imaginary axis and sign of `g(x)` for `‖x‖ ≥ √2` -/

private lemma theta2_imPt_ge (t : ℝ) (ht : 0 < t) :
    (theta2 (imPt t ht)).im = 0 ∧ 2 * Real.exp (-π * t / 4) ≤ (theta2 (imPt t ht)).re := by
  have him : (theta2 (imPt t ht)).im = 0 := im_eq_zero_of_negConj_eq theta2_negConj t ht
  refine ⟨him, ?_⟩
  have hterm : ∀ n : ℕ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (imPt t ht : ℂ)) =
      ((Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1; simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hr_lt : Real.exp (-π * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum_r : Summable fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left
        (Real.exp (-π * t / 4)))
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (1 / 4 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have hpi : 0 < π * t := mul_pos Real.pi_pos ht
    nlinarith
  have hval : theta2 (imPt t ht) =
      ((2 * ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) : ℝ) : ℂ) := by
    rw [theta2_eq_two_mul_tsum_nat]
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum]
    push_cast; rfl
  rw [hval, Complex.ofReal_re]
  have hle : Real.exp (-π * t / 4) ≤ ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) := by
    have h0 := hsum_r.le_tsum 0 (fun n _ => (Real.exp_pos _).le)
    convert h0 using 2; ring
  linarith

private lemma theta3_imPt_ge (t : ℝ) (ht : 0 < t) :
    (theta3 (imPt t ht)).im = 0 ∧ 1 + 2 * Real.exp (-π * t) ≤ (theta3 (imPt t ht)).re := by
  have him : (theta3 (imPt t ht)).im = 0 := im_eq_zero_of_negConj_eq theta3_negConj t ht
  refine ⟨him, ?_⟩
  have hterm : ∀ n : ℕ, cexp (π * I * ((n : ℂ) + 1) ^ 2 * (imPt t ht : ℂ)) =
      ((Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1; simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hr_lt : Real.exp (-π * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hsum_r : Summable fun n : ℕ => Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hsq : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hpi : 0 < π * t := mul_pos Real.pi_pos ht
    push_cast; nlinarith
  have hhs := hasSum_nat_jacobiTheta (imPt t ht).2
  have hval : theta3 (imPt t ht) =
      ((1 + 2 * ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) : ℝ) : ℂ) := by
    have hts := hhs.tsum_eq
    change (∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1) ^ 2 * (imPt t ht : ℂ))) =
        (theta3 (imPt t ht) - 1) / 2 at hts
    simp_rw [hterm] at hts
    rw [← Complex.ofReal_tsum] at hts
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination -2 * hts
  rw [hval, Complex.ofReal_re]
  have hle : Real.exp (-π * t) ≤ ∑' n : ℕ, Real.exp (-π * ((n : ℝ) + 1) ^ 2 * t) := by
    have h0 := hsum_r.le_tsum 0 (fun n _ => (Real.exp_pos _).le)
    convert h0 using 2; ring
  linarith

private lemma theta4_pow_four_imPt_pos (t : ℝ) (ht : 0 < t) :
    (theta4 (imPt t ht) ^ 4).im = 0 ∧ 0 < (theta4 (imPt t ht) ^ 4).re := by
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hS : ModularGroup.S • imPt t⁻¹ hinv_pos = imPt t ht := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.modular_S_smul, coe_imPt]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp; simp [Complex.I_sq]
  have h4 := theta4_S_smul_pow_four (imPt t⁻¹ hinv_pos)
  rw [hS] at h4
  have h2 := theta2_imPt_ge t⁻¹ hinv_pos
  have h2_coe : theta2 (imPt t⁻¹ hinv_pos) = ((theta2 (imPt t⁻¹ hinv_pos)).re : ℂ) := by
    apply Complex.ext <;> simp [h2.1]
  have h2_pos : 0 < (theta2 (imPt t⁻¹ hinv_pos)).re := lt_of_lt_of_le (by positivity) h2.2
  have h4_eq : theta4 (imPt t ht) ^ 4 =
      (((t⁻¹) ^ 2 * (theta2 (imPt t⁻¹ hinv_pos)).re ^ 4 : ℝ) : ℂ) := by
    rw [h4]; nth_rw 1 [h2_coe]
    simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [h4_eq, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

private lemma discriminant_imPt_pos (t : ℝ) (ht : 0 < t) :
    (ModularForm.discriminant (imPt t ht)).im = 0 ∧
      0 < (ModularForm.discriminant (imPt t ht)).re := by
  have h2 := theta2_imPt_ge t ht
  have h3 := theta3_imPt_ge t ht
  have h4 := theta4_pow_four_imPt_pos t ht
  have h2_pos : 0 < (theta2 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h2.2
  have h3_pos : 0 < (theta3 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h3.2
  have h2_c : theta2 (imPt t ht) = ((theta2 (imPt t ht)).re : ℂ) := by
    apply Complex.ext <;> simp [h2.1]
  have h3_c : theta3 (imPt t ht) = ((theta3 (imPt t ht)).re : ℂ) := by
    apply Complex.ext <;> simp [h3.1]
  have h4_c : theta4 (imPt t ht) ^ 4 = ((theta4 (imPt t ht) ^ 4).re : ℂ) := by
    apply Complex.ext <;> simp [h4.1]
  have hΔ : ModularForm.discriminant (imPt t ht) =
      (((theta2 (imPt t ht)).re ^ 8 * (theta3 (imPt t ht)).re ^ 8 *
        (theta4 (imPt t ht) ^ 4).re ^ 2 / 256 : ℝ) : ℂ) := by
    rw [discriminant_eq_theta,
      show (theta2 (imPt t ht) * theta3 (imPt t ht) * theta4 (imPt t ht)) ^ 8 =
        theta2 (imPt t ht) ^ 8 * theta3 (imPt t ht) ^ 8 * (theta4 (imPt t ht) ^ 4) ^ 2 by ring,
      h2_c, h3_c, h4_c]
    push_cast; rfl
  rw [hΔ, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by have := h4.2; positivity⟩

private lemma phi0_imPt_nonneg (t : ℝ) (ht : 0 < t) :
    (phi0 (imPt t ht)).im = 0 ∧ 0 ≤ (phi0 (imPt t ht)).re := by
  have hE2 := im_eq_zero_of_negConj_eq E2_negConj t ht
  have hE4 := im_eq_zero_of_negConj_eq E₄_negConj t ht
  have hE6 := im_eq_zero_of_negConj_eq E₆_negConj t ht
  have hΔ := discriminant_imPt_pos t ht
  have hnum_im : (E2 (imPt t ht) * E₄ (imPt t ht) - E₆ (imPt t ht)).im = 0 := by
    simp [Complex.sub_im, Complex.mul_im, hE2, hE4, hE6]
  have hnum_c : E2 (imPt t ht) * E₄ (imPt t ht) - E₆ (imPt t ht) =
      (((E2 (imPt t ht) * E₄ (imPt t ht) - E₆ (imPt t ht)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hnum_im]
  have hΔ_c : ModularForm.discriminant (imPt t ht) =
      (((ModularForm.discriminant (imPt t ht)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hΔ.1]
  have hphi : phi0 (imPt t ht) =
      ((((E2 (imPt t ht) * E₄ (imPt t ht) - E₆ (imPt t ht)).re ^ 2 /
        (ModularForm.discriminant (imPt t ht)).re : ℝ)) : ℂ) := by
    unfold phi0; rw [hnum_c, hΔ_c]; push_cast; rfl
  rw [hphi, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg (sq_nonneg _) hΔ.2.le⟩

private lemma psiI_imPt_pos (t : ℝ) (ht : 0 < t) :
    (psiI (imPt t ht)).im = 0 ∧ 0 < (psiI (imPt t ht)).re := by
  have h2 := theta2_imPt_ge t ht
  have h3 := theta3_imPt_ge t ht
  have h4 := theta4_pow_four_imPt_pos t ht
  have h2_pos : 0 < (theta2 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h2.2
  have h3_pos : 0 < (theta3 (imPt t ht)).re := lt_of_lt_of_le (by positivity) h3.2
  set U : ℝ := (theta2 (imPt t ht)).re ^ 4
  set V : ℝ := (theta3 (imPt t ht)).re ^ 4
  set W : ℝ := (theta4 (imPt t ht) ^ 4).re
  have hU : 0 < U := by positivity
  have hV : 0 < V := by positivity
  have hW : 0 < W := h4.2
  have h2c : theta2 (imPt t ht) ^ 4 = (U : ℂ) := by
    have : theta2 (imPt t ht) = ((theta2 (imPt t ht)).re : ℂ) := by
      apply Complex.ext <;> simp [h2.1]
    rw [this]; simp [U]
  have h3c : theta3 (imPt t ht) ^ 4 = (V : ℂ) := by
    have : theta3 (imPt t ht) = ((theta3 (imPt t ht)).re : ℂ) := by
      apply Complex.ext <;> simp [h3.1]
    rw [this]; simp [V]
  have h4c : theta4 (imPt t ht) ^ 4 = (W : ℂ) := by
    apply Complex.ext <;> simp [W, h4.1]
  have hpsi : psiI (imPt t ht) =
      (((128 * U * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) / (V ^ 2 * W ^ 2) : ℝ)) : ℂ) := by
    unfold psiI
    rw [show theta2 (imPt t ht) ^ 8 = (theta2 (imPt t ht) ^ 4) ^ 2 by ring,
      show theta3 (imPt t ht) ^ 8 = (theta3 (imPt t ht) ^ 4) ^ 2 by ring,
      show theta4 (imPt t ht) ^ 8 = (theta4 (imPt t ht) ^ 4) ^ 2 by ring,
      h2c, h3c, h4c]
    push_cast; rfl
  rw [hpsi, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

private lemma psiS_imPt_eq_sq_mul_psiI (t : ℝ) (ht : 0 < t) :
    psiS (imPt t ht) = ((t ^ 2 : ℝ) : ℂ) * psiI (imPt t⁻¹ (inv_pos.mpr ht)) := by
  have hS : ModularGroup.S • imPt t ht = imPt t⁻¹ (inv_pos.mpr ht) := by
    apply UpperHalfPlane.ext
    simp only [UpperHalfPlane.modular_S_smul, coe_imPt]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp; simp [Complex.I_sq]
  have h := z_sq_mul_psiI_S_smul (imPt t ht)
  rw [hS] at h
  have hz2 : (imPt t ht : ℂ) ^ 2 = ((-(t ^ 2) : ℝ) : ℂ) := by
    simp only [coe_imPt]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [hz2] at h; push_cast at h ⊢; linear_combination h

private lemma psiS_imPt_pos (t : ℝ) (ht : 0 < t) :
    (psiS (imPt t ht)).im = 0 ∧ 0 < (psiS (imPt t ht)).re := by
  have hI := psiI_imPt_pos t⁻¹ (inv_pos.mpr ht)
  rw [psiS_imPt_eq_sq_mul_psiI t ht, Complex.im_ofReal_mul, Complex.re_ofReal_mul, hI.1, mul_zero]
  exact ⟨rfl, mul_pos (sq_pos_of_pos ht) hI.2⟩

/-- Nonpositivity `g(x) ≤ 0` of Viazovska's magic function for all `‖x‖ ≥ √2`. -/
theorem magicFunction_nonpos_of_sqrt_two_le {x : E8} (hx : Real.sqrt 2 ≤ ‖x‖) :
    magicFunction x ≤ 0 := by
  have hstrict : ∀ y : E8, Real.sqrt 2 < ‖y‖ → magicFunction y ≤ 0 := by
    intro y hy
    have ha_le : a y ≤ 0 := by
      rw [a_eq_laplace hy]
      have hint_np : ∫ t in Set.Ioi (0 : ℝ),
          (-(t ^ 2) * (phi0 (UpperHalfPlane.ofComplex (I * (t⁻¹ : ℂ)))).re) *
            Real.exp (-π * ‖y‖ ^ 2 * t) ≤ 0 := by
        refine setIntegral_nonpos measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hpos : 0 < t⁻¹ := inv_pos.mpr ht
        rw [← Complex.ofReal_inv, ofComplex_eq_mk_of_im_pos (by simpa using hpos)]
        have h1 : 0 ≤ t ^ 2 * (phi0 (imPt t⁻¹ hpos)).re * Real.exp (-π * ‖y‖ ^ 2 * t) :=
          mul_nonneg (mul_nonneg (sq_nonneg t) (phi0_imPt_nonneg t⁻¹ hpos).2) (Real.exp_pos _).le
        change -(t ^ 2) * (phi0 (imPt t⁻¹ hpos)).re * Real.exp (-π * ‖y‖ ^ 2 * t) ≤ 0
        linarith
      have hfac : 0 ≤ 4 * Real.sin (π * ‖y‖ ^ 2 / 2) ^ 2 := by positivity
      nlinarith
    have hb_ge : 0 ≤ b y := by
      rw [b_eq_laplace hy]
      have hint_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
          (psiS (UpperHalfPlane.ofComplex (I * (t : ℂ)))).re *
            Real.exp (-π * ‖y‖ ^ 2 * t) := by
        refine setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [ofComplex_eq_mk_of_im_pos (by simpa using ht)]
        exact mul_nonneg (psiS_imPt_pos t ht).2.le (Real.exp_pos _).le
      have hfac : 0 ≤ 4 * Real.sin (π * ‖y‖ ^ 2 / 2) ^ 2 := by positivity
      exact mul_nonneg hfac hint_nn
    rw [magicFunction_apply]
    have hpa : 0 ≤ π / 8640 := by positivity
    have hpb : 0 ≤ 1 / (240 * π) := by positivity
    nlinarith
  have hlim : Filter.Tendsto (fun s : ℝ => magicFunction (s • x))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (magicFunction x)) := by
    have hcont : Continuous (fun s : ℝ => magicFunction (s • x)) :=
      magicFunction.continuous.comp (continuous_id.smul continuous_const)
    simpa [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  refine hstrict (s • x) ?_
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith

/-! #### Elementary two-case positivity proof for `ĝ(ξ) ≥ 0` -/

private lemma exp_neg_five_pi_div_six_lt : Real.exp (-5 * π / 6) < 731 / 10000 := by
  have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hx : (13089 / 10000 : ℝ) ≤ 5 * π / 12 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg (x := (13089 / 10000 : ℝ)) (by norm_num) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have h1 : (37 / 10 : ℝ) < Real.exp (13089 / 10000) := by norm_num at hsum ⊢; linarith
  have h2 : (37 / 10 : ℝ) < Real.exp (5 * π / 12) := lt_of_lt_of_le h1 (Real.exp_le_exp.mpr hx)
  have hsq : (10000 / 731 : ℝ) < Real.exp (5 * π / 6) := by
    have hp : (37 / 10 : ℝ) ^ 2 < Real.exp (5 * π / 12) ^ 2 := by gcongr
    rw [← Real.exp_nat_mul] at hp
    have harg : (2 : ℕ) * (5 * π / 12) = 5 * π / 6 := by push_cast; ring
    rw [harg] at hp
    norm_num at hp ⊢; linarith
  rw [show -5 * π / 6 = -(5 * π / 6) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num at hsq ⊢; linarith)

private lemma exp_neg_six_pi_div_five_lt : Real.exp (-6 * π / 5) < 231 / 10000 := by
  have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hy : (9424 / 10000 : ℝ) ≤ 3 * π / 10 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg (x := (9424 / 10000 : ℝ)) (by norm_num) 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have h1 : (25659 / 10000 : ℝ) < Real.exp (9424 / 10000) := by norm_num at hsum ⊢; linarith
  have h2 : (25659 / 10000 : ℝ) < Real.exp (3 * π / 10) :=
    lt_of_lt_of_le h1 (Real.exp_le_exp.mpr hy)
  have hpow : (10000 / 231 : ℝ) < Real.exp (6 * π / 5) := by
    have hp : (25659 / 10000 : ℝ) ^ 4 < Real.exp (3 * π / 10) ^ 4 := by gcongr
    rw [← Real.exp_nat_mul] at hp
    have harg : (4 : ℕ) * (3 * π / 10) = 6 * π / 5 := by push_cast; ring
    rw [harg] at hp
    norm_num at hp ⊢; linarith
  rw [show -6 * π / 5 = -(6 * π / 5) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num at hpow ⊢; linarith)

private lemma nat_pow_six_le_729_mul_6_pow (n : ℕ) :
    (n + 3 : ℝ) ^ 6 ≤ 729 * (6 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hstep : ((k + 1 + 3 : ℕ) : ℝ) ^ 6 ≤ 6 * ((k + 3 : ℕ) : ℝ) ^ 6 := by
      have hk : (3 : ℝ) ≤ (k + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
      have hratio : ((k + 1 + 3 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * ((k + 3 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((k + 1 + 3 : ℕ) : ℝ) ^ 6 ≤ ((4 / 3 : ℝ) * ((k + 3 : ℕ) : ℝ)) ^ 6 := by gcongr
        _ = (4096 / 729 : ℝ) * ((k + 3 : ℕ) : ℝ) ^ 6 := by ring
        _ ≤ 6 * ((k + 3 : ℕ) : ℝ) ^ 6 := by gcongr; norm_num
    have hcast1 : ((k + 1 : ℕ) + 3 : ℝ) = ((k + 1 + 3 : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((k : ℝ) + 3) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1]
    calc ((k + 1 + 3 : ℕ) : ℝ) ^ 6 ≤ 6 * ((k + 3 : ℕ) : ℝ) ^ 6 := hstep
      _ = 6 * ((k : ℝ) + 3) ^ 6 := by rw [hcast2]
      _ ≤ 6 * (729 * (6 : ℝ) ^ k) := by gcongr
      _ = 729 * (6 : ℝ) ^ (k + 1) := by ring

private lemma norm_tsum_sigma_tail3_le {k : ℕ} (hk : k ≤ 5) {s : ℝ} (hs : 5 / 6 ≤ s) :
    ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 3) : ℂ) *
        cexp (2 * π * I * (imPt s (by linarith) : ℂ)) ^ (n + 3)‖ ≤
      800 * Real.exp (-2 * π * s) ^ 3 := by
  have hs0 : 0 < s := by linarith
  set z : ℍ := imPt s hs0
  set q : ℂ := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * s) := by
    simp only [q, z, coe_imPt, Complex.norm_exp]; congr 1
    have : 2 * π * I * (I * (s : ℂ)) = ((-2 * π * s : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [this, Complex.ofReal_re]
  have ha_lt : Real.exp (-π * s) < 731 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_five_pi_div_six_lt
  have ha_pos : 0 < Real.exp (-π * s) := Real.exp_pos _
  have hq_sq : Real.exp (-2 * π * s) = Real.exp (-π * s) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_lt : ‖q‖ < 535 / 100000 := by rw [hqn, hq_sq]; nlinarith
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have h6q : 6 * ‖q‖ < 1 / 20 := by linarith
  have hle : ∀ n : ℕ,
      ‖(ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖ ≤
        729 * ‖q‖ ^ 3 * (6 * ‖q‖) ^ n := by
    intro n
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hsig : (ArithmeticFunction.sigma k (n + 3) : ℝ) ≤ (n + 3 : ℝ) ^ 6 := by
      have h1 : ArithmeticFunction.sigma k (n + 3) ≤ (n + 3) ^ (k + 1) :=
        ArithmeticFunction.sigma_le_pow_succ k (n + 3)
      have h2 : (n + 3) ^ (k + 1) ≤ (n + 3) ^ 6 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h1.trans h2
    have h6 := nat_pow_six_le_729_mul_6_pow n
    calc (ArithmeticFunction.sigma k (n + 3) : ℝ) * ‖q‖ ^ (n + 3)
        ≤ (729 * (6 : ℝ) ^ n) * ‖q‖ ^ (n + 3) := by gcongr; exact hsig.trans h6
      _ = 729 * ‖q‖ ^ 3 * (6 * ‖q‖) ^ n := by rw [pow_add, mul_pow]; ring
  have hgeom : Summable fun n : ℕ => 729 * ‖q‖ ^ 3 * (6 * ‖q‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hns : Summable fun n : ℕ => ‖(ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  calc ‖∑' n : ℕ, (ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖
      ≤ ∑' n : ℕ, ‖(ArithmeticFunction.sigma k (n + 3) : ℂ) * q ^ (n + 3)‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, 729 * ‖q‖ ^ 3 * (6 * ‖q‖) ^ n := hns.tsum_le_tsum hle hgeom
    _ = 729 * ‖q‖ ^ 3 / (1 - 6 * ‖q‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]; ring
    _ ≤ 800 * ‖q‖ ^ 3 := by
        rw [div_le_iff₀ (by linarith)]
        have h3 : 0 ≤ ‖q‖ ^ 3 := pow_nonneg hq_pos.le 3
        nlinarith
    _ = 800 * Real.exp (-2 * π * s) ^ 3 := by rw [hqn]

private lemma E2_mul_E4_sub_E6_imPt_bounds {s : ℝ} (hs : 5 / 6 ≤ s) :
    let z : ℍ := imPt s (by linarith)
    let q : ℝ := Real.exp (-2 * π * s)
    720 * q ≤ (E2 z * E₄ z - E₆ z).re ∧
      (E2 z * E₄ z - E₆ z).re ≤ (720 + 12960 * q + 800000 * q ^ 2) * q := by
  intro z q
  have hs0 : 0 < s := by linarith
  have ha_lt : Real.exp (-π * s) < 731 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_five_pi_div_six_lt
  have ha_pos : 0 < Real.exp (-π * s) := Real.exp_pos _
  have hq_sq : q = Real.exp (-π * s) ^ 2 := by
    simp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_lt : q < 535 / 100000 := by rw [hq_sq]; nlinarith
  have hq_pos : 0 < q := Real.exp_pos _
  have hqc : cexp (2 * π * I * (z : ℂ)) = (q : ℂ) := by
    simp only [q, z, coe_imPt, Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hpeel : ∀ (k : ℕ) (hk : 2 ≤ k),
      (∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) (n + 2) : ℂ) *
          cexp (2 * π * I * (z : ℂ)) ^ (n + 2)) =
        (ArithmeticFunction.sigma (k - 1) 2 : ℂ) * (q : ℂ) ^ 2 +
          ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) (n + 3) : ℂ) *
            cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := by
    intro k hk
    have hS : Summable fun n : ℕ =>
        (ArithmeticFunction.sigma (k - 1) (n + 2) : ℂ) * cexp (2 * π * I * (z : ℂ)) ^ (n + 2) :=
      (summable_nat_add_iff 2).mpr (summable_sigma_mul_cexp_pow (by omega) z)
    rw [hS.tsum_eq_zero_add, zero_add, hqc]
  set R2 : ℂ := E2 z - (1 - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2)
  set R4 : ℂ := E₄ z - (1 + 240 * (q : ℂ) + 2160 * (q : ℂ) ^ 2)
  set R6 : ℂ := E₆ z - (1 - 504 * (q : ℂ) - 16632 * (q : ℂ) ^ 2)
  have hR2 : ‖R2‖ ≤ 24 * 800 * q ^ 3 := by
    have heq : R2 = -24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := by
      have h1 := E2_sub_lin_eq_tail z
      have hp := hpeel 2 (by norm_num)
      have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
      rw [hp, hqc, hs2] at h1
      simp only [R2]; rw [hqc]; push_cast at h1 ⊢; linear_combination h1
    rw [heq, norm_mul, norm_neg, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail3_le (k := 1) (by norm_num) hs
    linarith
  have hR4 : ‖R4‖ ≤ 240 * 800 * q ^ 3 := by
    have heq : R4 = 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := by
      have h1 := E₄_sub_lin_eq_tail z
      have hp := hpeel 4 (by norm_num)
      have hs2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
      rw [hp, hqc, hs2] at h1
      simp only [R4]; rw [hqc]; push_cast at h1 ⊢; linear_combination h1
    rw [heq, norm_mul, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail3_le (k := 3) (by norm_num) hs
    linarith
  have hR6 : ‖R6‖ ≤ 504 * 800 * q ^ 3 := by
    have heq : R6 = -504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℂ) *
        cexp (2 * π * I * (z : ℂ)) ^ (n + 3) := by
      have h1 := E₆_sub_lin_eq_tail z
      have hp := hpeel 6 (by norm_num)
      have hs2 : ArithmeticFunction.sigma 5 2 = 33 := by decide
      rw [hp, hqc, hs2] at h1
      simp only [R6]; rw [hqc]; push_cast at h1 ⊢; linear_combination h1
    rw [heq, norm_mul, norm_neg, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail3_le (k := 5) (by norm_num) hs
    linarith
  have hE4_le : ‖E₄ z‖ ≤ 24 / 10 := by
    have heq : E₄ z = R4 + (((1 + 240 * q + 2160 * q ^ 2 : ℝ)) : ℂ) := by
      simp only [R4]; push_cast; ring
    rw [heq]
    have htri := norm_add_le R4 (((1 + 240 * q + 2160 * q ^ 2 : ℝ)) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
    nlinarith [sq_nonneg q, pow_nonneg hq_pos.le 3]
  have hE2_poly : ‖(1 : ℂ) - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2‖ ≤ 1 := by
    have heq : (1 : ℂ) - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2 =
        (((1 - 24 * q - 72 * q ^ 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have hrem_eq : E2 z * E₄ z - E₆ z - (720 * (q : ℂ) + 12960 * (q : ℂ) ^ 2) =
      R2 * E₄ z + (1 - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2) * R4 - R6 -
        (69120 * (q : ℂ) ^ 3 + 155520 * (q : ℂ) ^ 4) := by
    simp only [R2, R4, R6]; ring
  have hrem_le : ‖E2 z * E₄ z - E₆ z - (720 * (q : ℂ) + 12960 * (q : ℂ) ^ 2)‖ ≤
      800000 * q ^ 3 := by
    rw [hrem_eq]
    have h1 := norm_sub_le (R2 * E₄ z + (1 - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2) * R4 - R6)
      (69120 * (q : ℂ) ^ 3 + 155520 * (q : ℂ) ^ 4)
    have h2 := norm_sub_le (R2 * E₄ z + (1 - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2) * R4) R6
    have h3 := norm_add_le (R2 * E₄ z) ((1 - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2) * R4)
    have hm1 : ‖R2 * E₄ z‖ ≤ (24 * 800 * q ^ 3) * (24 / 10) := by rw [norm_mul]; gcongr
    have hm2 : ‖(1 - 24 * (q : ℂ) - 72 * (q : ℂ) ^ 2) * R4‖ ≤ 1 * (240 * 800 * q ^ 3) := by
      rw [norm_mul]; gcongr
    have hm4 : ‖(69120 : ℂ) * (q : ℂ) ^ 3 + 155520 * (q : ℂ) ^ 4‖ =
        69120 * q ^ 3 + 155520 * q ^ 4 := by
      have : (69120 : ℂ) * (q : ℂ) ^ 3 + 155520 * (q : ℂ) ^ 4 =
          (((69120 * q ^ 3 + 155520 * q ^ 4 : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hq3_pos : 0 < q ^ 3 := pow_pos hq_pos 3
    have hq4 : q ^ 4 = q * q ^ 3 := by ring
    rw [hm4, hq4] at h1
    nlinarith
  have hre_abs : |(E2 z * E₄ z - E₆ z).re - (720 * q + 12960 * q ^ 2)| ≤ 800000 * q ^ 3 := by
    have h := Complex.abs_re_le_norm (E2 z * E₄ z - E₆ z - (720 * (q : ℂ) + 12960 * (q : ℂ) ^ 2))
    have hre : (E2 z * E₄ z - E₆ z - (720 * (q : ℂ) + 12960 * (q : ℂ) ^ 2)).re =
        (E2 z * E₄ z - E₆ z).re - (720 * q + 12960 * q ^ 2) := by
      have : (720 * (q : ℂ) + 12960 * (q : ℂ) ^ 2) = (((720 * q + 12960 * q ^ 2 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [this, Complex.sub_re, Complex.ofReal_re]
    rw [hre] at h
    exact h.trans hrem_le
  have hlo := (abs_le.mp hre_abs).1
  have hhi := (abs_le.mp hre_abs).2
  have hq3 : q ^ 3 = q ^ 2 * q := by ring
  constructor
  · nlinarith [sq_nonneg q]
  · linarith

private lemma E₄_imPt_ge_one {s : ℝ} (hs : 5 / 6 ≤ s) :
    1 ≤ (E₄ (imPt s (by linarith))).re := by
  have hs0 : 0 < s := by linarith
  set z : ℍ := imPt s hs0
  set q : ℝ := Real.exp (-2 * π * s)
  have ha_lt : Real.exp (-π * s) < 731 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_five_pi_div_six_lt
  have ha_pos : 0 < Real.exp (-π * s) := Real.exp_pos _
  have hq_sq : q = Real.exp (-π * s) ^ 2 := by
    simp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_lt : q < 535 / 100000 := by rw [hq_sq]; nlinarith
  have hq_pos : 0 < q := Real.exp_pos _
  have hqc : cexp (2 * π * I * (z : ℂ)) = (q : ℂ) := by
    simp only [q, z, coe_imPt, Complex.ofReal_exp]
    congr 1; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have ht4 : ‖E₄ z - (1 + 240 * (q : ℂ))‖ ≤ 240 * 160 * q ^ 2 := by
    have h1 := E₄_sub_lin_eq_tail z
    rw [← hqc, h1, norm_mul, Complex.norm_ofNat]
    have h := norm_tsum_sigma_tail_le (k := 3) (by norm_num) (z := z) (by simp [z, imPt]; linarith)
    have hq4 : Real.exp (-4 * π * z.im) = q ^ 2 := by
      simp only [q, z, imPt_im]
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hq4] at h; linarith
  have hre : |(E₄ z).re - (1 + 240 * q)| ≤ 240 * 160 * q ^ 2 := by
    have h := Complex.abs_re_le_norm (E₄ z - (1 + 240 * (q : ℂ)))
    have h1 : (E₄ z - (1 + 240 * (q : ℂ))).re = (E₄ z).re - (1 + 240 * q) := by
      have : (1 + 240 * (q : ℂ)) = (((1 + 240 * q : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.sub_re, Complex.ofReal_re]
    rw [h1] at h; exact h.trans ht4
  have hlo := (abs_le.mp hre).1
  nlinarith

private lemma theta4_imPt_bounds {s : ℝ} (hs : 5 / 6 ≤ s) :
    let z : ℍ := imPt s (by linarith)
    let a : ℝ := Real.exp (-π * s)
    (theta4 z).im = 0 ∧ 1 - 2 * a - 3 * a ^ 2 ≤ (theta4 z).re ∧ (theta4 z).re ≤ 1 := by
  intro z a
  have hs0 : 0 < s := by linarith
  have him : (theta4 z).im = 0 := im_eq_zero_of_negConj_eq theta4_negConj s hs0
  have ha_lt : a < 731 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_five_pi_div_six_lt
  have ha_pos : 0 < a := Real.exp_pos _
  have hz' : 1 / 2 ≤ ((1 : ℝ) +ᵥ z).im := by simp [z, imPt, UpperHalfPlane.vadd_im]; linarith
  have h := norm_theta3_sub_one_sub_two_exp_le hz'
  have hv : cexp (π * I * (((1 : ℝ) +ᵥ z : ℍ) : ℂ)) = -(a : ℂ) := by
    have hz1 : (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = 1 + I * (s : ℂ) := by
      simp [z, imPt, UpperHalfPlane.coe_vadd, add_comm]
    rw [hz1, mul_add, Complex.exp_add, mul_one, Complex.exp_pi_mul_I]
    simp only [a, Complex.ofReal_exp]
    have harg : π * I * (I * (s : ℂ)) = ((-π * s : ℝ) : ℂ) := by
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rw [harg]; ring
  rw [theta3_vadd_one, hv, UpperHalfPlane.vadd_im] at h
  have hsq : Real.exp (-2 * π * z.im) = a ^ 2 := by
    simp only [a, z, imPt_im]
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq] at h
  have hre : |(theta4 z).re - (1 - 2 * a)| ≤ 3 * a ^ 2 := by
    have h1 := Complex.abs_re_le_norm (theta4 z - 1 - 2 * -(a : ℂ))
    have h2 : (theta4 z - 1 - 2 * -(a : ℂ)).re = (theta4 z).re - (1 - 2 * a) := by
      have : theta4 z - 1 - 2 * -(a : ℂ) = theta4 z - (((1 - 2 * a : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.sub_re, Complex.ofReal_re]
    rw [h2] at h1; exact h1.trans h
  refine ⟨him, by linarith [(abs_le.mp hre).1], by nlinarith [(abs_le.mp hre).2]⟩

private lemma A_ghat_nonneg_of_le (t : ℝ) (ht : 0 < t) (hcase : t ≤ 6 / 5) :
    0 ≤ (π / 8640) * (-(t ^ 2) * (phi0 (imPt t⁻¹ (inv_pos.mpr ht))).re) +
      (1 / (240 * π)) * (psiS (imPt t ht)).re := by
  have hpi_hi : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  set s : ℝ := t⁻¹
  have hs : 5 / 6 ≤ s := by
    have h1 : (5 / 6 : ℝ) = (6 / 5)⁻¹ := by norm_num
    rw [h1]; exact inv_anti₀ ht hcase
  have hs0 : 0 < s := inv_pos.mpr ht
  set z : ℍ := imPt s hs0
  set a : ℝ := Real.exp (-π * s)
  set q : ℝ := a ^ 2
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 731 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_five_pi_div_six_lt
  have hq_eq : q = Real.exp (-2 * π * s) := by
    simp only [q, a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_lt : q < 535 / 100000 := by nlinarith
  have h2 := theta2_imPt_ge s hs0
  have h3 := theta3_imPt_ge s hs0
  have h4 : (theta4 z).im = 0 ∧ 1 - 2 * a - 3 * a ^ 2 ≤ (theta4 z).re ∧ (theta4 z).re ≤ 1 :=
    theta4_imPt_bounds hs
  have hΔ := discriminant_imPt_pos s hs0
  set U : ℝ := (theta2 z).re ^ 4
  set V : ℝ := (theta3 z).re ^ 4
  set W : ℝ := (theta4 z).re ^ 4
  have h2_pos : 0 < (theta2 z).re := lt_of_lt_of_le (by positivity) h2.2
  have h3_pos : 0 < (theta3 z).re := lt_of_lt_of_le (by positivity) h3.2
  have h4_pos : 0 < (theta4 z).re := by nlinarith [h4.2.1]
  have hU_ge : 16 * a ≤ U := by
    have hp : (2 * Real.exp (-π * s / 4)) ^ 4 ≤ (theta2 z).re ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2.2 4
    have heq : (2 * Real.exp (-π * s / 4)) ^ 4 = 16 * a := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : (4 : ℕ) * (-π * s / 4) = -π * s := by push_cast; ring
      rw [harg, show (2 : ℝ) ^ 4 = 16 by norm_num]
    linarith
  have hVW_ge : 1 - 32 * q ≤ V * W := by
    have hprod : 1 - 8 * q ≤ (theta3 z).re * (theta4 z).re := by
      have h1 : (1 + 2 * a) * (1 - 2 * a - 3 * a ^ 2) ≤ (theta3 z).re * (theta4 z).re :=
        mul_le_mul h3.2 h4.2.1 (by nlinarith) (by linarith)
      nlinarith [sq_nonneg a]
    have hpow : (1 - 8 * q) ^ 4 ≤ ((theta3 z).re * (theta4 z).re) ^ 4 :=
      pow_le_pow_left₀ (by nlinarith) hprod 4
    have hbern : 1 - 32 * q ≤ (1 - 8 * q) ^ 4 := by
      have hid : (1 - 8 * q) ^ 4 - (1 - 32 * q) =
          (8 * q) ^ 2 * ((8 * q - 2) ^ 2 + 2) := by ring
      nlinarith [sq_nonneg (8 * q), sq_nonneg (8 * q - 2)]
    have hmul : ((theta3 z).re * (theta4 z).re) ^ 4 = V * W := by simp only [V, W]; ring
    linarith
  have h2c : theta2 z = ((theta2 z).re : ℂ) := Complex.ext rfl h2.1
  have h3c : theta3 z = ((theta3 z).re : ℂ) := Complex.ext rfl h3.1
  have h4c : theta4 z = ((theta4 z).re : ℂ) := Complex.ext rfl h4.1
  have hV_eq : V = U + W := by
    have hj := jacobi_abstruse_identity z
    rw [h2c, h3c, h4c] at hj
    exact_mod_cast hj
  have hmid : 5 + 352 * q ≤ 2 * U ^ 2 + 5 * U * W + 5 * W ^ 2 := by
    have heq : 2 * U ^ 2 + 5 * U * W + 5 * W ^ 2 = 2 * U ^ 2 + 5 * (V * W) := by
      rw [hV_eq]; ring
    have hU2 : 256 * q ≤ U ^ 2 := by
      have hp : (16 * a) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by positivity) hU_ge 2
      nlinarith
    linarith
  have hE : 720 * q ≤ (E2 z * E₄ z - E₆ z).re ∧
      (E2 z * E₄ z - E₆ z).re ≤ (720 + 12960 * q + 800000 * q ^ 2) * q := by
    have h := E2_mul_E4_sub_E6_imPt_bounds hs
    dsimp only at h
    rw [← hq_eq] at h
    exact h
  have hE_hi : (E2 z * E₄ z - E₆ z).re ≤ 813 * q := by
    have h1 : 720 + 12960 * q + 800000 * q ^ 2 ≤ 813 := by nlinarith
    have h2' : (720 + 12960 * q + 800000 * q ^ 2) * q ≤ 813 * q :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    exact hE.2.trans h2'
  have hE_nn : 0 ≤ (E2 z * E₄ z - E₆ z).re := le_trans (by positivity) hE.1
  have hkey : 256 * π ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2 ≤
      4608 * U ^ 3 * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) := by
    have hU3 : 4096 * a ^ 3 ≤ U ^ 3 := by
      have hp : (16 * a) ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (by positivity) hU_ge 3
      linarith
    have hLHS : 4608 * (4096 * a ^ 3) * (5 + 352 * q) ≤
        4608 * U ^ 3 * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) := by
      have h1 : 0 ≤ 4096 * a ^ 3 := by positivity
      have h2' : 0 ≤ 5 + 352 * q := by positivity
      gcongr
    have hRHS : 256 * π ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2 ≤
        256 * (31416 / 10000) ^ 2 * (813 * q) ^ 2 := by
      have hp1 : π ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
      have hp2 : (E2 z * E₄ z - E₆ z).re ^ 2 ≤ (813 * q) ^ 2 :=
        pow_le_pow_left₀ hE_nn hE_hi 2
      gcongr
    have hpoly : 256 * (31416 / 10000 : ℝ) ^ 2 * 813 ^ 2 * a ≤
        4608 * 4096 * (5 + 352 * a ^ 2) := by
      have hdiff : 4608 * 4096 * (5 + 352 * a ^ 2) -
          256 * (31416 / 10000 : ℝ) ^ 2 * 813 ^ 2 * a =
          (4608 * 4096 * (5 + 352 * (731 / 10000 : ℝ) ^ 2) -
            256 * (31416 / 10000 : ℝ) ^ 2 * 813 ^ 2 * (731 / 10000)) +
          (731 / 10000 - a) *
            (256 * (31416 / 10000 : ℝ) ^ 2 * 813 ^ 2 -
              4608 * 4096 * 352 * (a + 731 / 10000)) := by ring
      have hc1 : (0 : ℝ) ≤ 4608 * 4096 * (5 + 352 * (731 / 10000 : ℝ) ^ 2) -
          256 * (31416 / 10000 : ℝ) ^ 2 * 813 ^ 2 * (731 / 10000) := by norm_num
      have hc2 : (0 : ℝ) ≤ 256 * (31416 / 10000 : ℝ) ^ 2 * 813 ^ 2 -
          4608 * 4096 * 352 * (a + 731 / 10000) := by linarith
      have hc3 : 0 ≤ (731 / 10000 - a) *
          (256 * (31416 / 10000 : ℝ) ^ 2 * 813 ^ 2 -
            4608 * 4096 * 352 * (a + 731 / 10000)) := mul_nonneg (by linarith) hc2
      linarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (pow_nonneg ha_pos.le 3)
    have hq4 : q ^ 2 = a * a ^ 3 := by simp only [q]; ring
    calc 256 * π ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2
        ≤ 256 * (31416 / 10000) ^ 2 * (813 * q) ^ 2 := hRHS
      _ = (256 * (31416 / 10000) ^ 2 * 813 ^ 2 * a) * a ^ 3 := by rw [mul_pow, hq4]; ring
      _ ≤ (4608 * 4096 * (5 + 352 * a ^ 2)) * a ^ 3 := hmul
      _ = 4608 * (4096 * a ^ 3) * (5 + 352 * q) := by simp only [q]; ring
      _ ≤ 4608 * U ^ 3 * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) := hLHS
  have hΔ_eq : (ModularForm.discriminant z).re = U ^ 2 * V ^ 2 * W ^ 2 / 256 := by
    have hd : ModularForm.discriminant z = (((U ^ 2 * V ^ 2 * W ^ 2 / 256 : ℝ)) : ℂ) := by
      rw [discriminant_eq_theta, h2c, h3c, h4c]
      simp only [U, V, W]; push_cast; ring
    rw [hd, Complex.ofReal_re]
  have hphi_eq : (phi0 z).re = (E2 z * E₄ z - E₆ z).re ^ 2 / (ModularForm.discriminant z).re := by
    have hE2 := im_eq_zero_of_negConj_eq E2_negConj s hs0
    have hE4 := im_eq_zero_of_negConj_eq E₄_negConj s hs0
    have hE6 := im_eq_zero_of_negConj_eq E₆_negConj s hs0
    have hnum_im : (E2 z * E₄ z - E₆ z).im = 0 := by
      rw [Complex.sub_im, Complex.mul_im]
      change (E2 (imPt s hs0)).re * (E₄ (imPt s hs0)).im +
          (E2 (imPt s hs0)).im * (E₄ (imPt s hs0)).re - (E₆ (imPt s hs0)).im = 0
      rw [hE2, hE4, hE6]; ring
    have hnum_c : E2 z * E₄ z - E₆ z = (((E2 z * E₄ z - E₆ z).re : ℝ) : ℂ) :=
      Complex.ext rfl hnum_im
    have hΔ_c : ModularForm.discriminant z = (((ModularForm.discriminant z).re : ℝ) : ℂ) :=
      Complex.ext rfl hΔ.1
    have hp : phi0 z =
        ((((E2 z * E₄ z - E₆ z).re ^ 2 / (ModularForm.discriminant z).re : ℝ)) : ℂ) := by
      unfold phi0; rw [hnum_c, hΔ_c]; push_cast; rfl
    rw [hp, Complex.ofReal_re]
  have hpsiI_eq : (psiI z).re =
      128 * U * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) / (V ^ 2 * W ^ 2) := by
    have hp : psiI z =
        (((128 * U * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) / (V ^ 2 * W ^ 2) : ℝ)) : ℂ) := by
      unfold psiI; rw [h2c, h3c, h4c]; simp only [U, V, W]; push_cast; ring
    rw [hp, Complex.ofReal_re]
  have hpsiS_re : (psiS (imPt t ht)).re = t ^ 2 * (psiI z).re := by
    rw [psiS_imPt_eq_sq_mul_psiI t ht, Complex.re_ofReal_mul]
  rw [hpsiS_re, hphi_eq, hpsiI_eq, hΔ_eq]
  have hU_pos : 0 < U := by positivity
  have hV_pos : 0 < V := by positivity
  have hW_pos : 0 < W := by positivity
  have hden_pos : 0 < 8640 * π * (U ^ 2 * V ^ 2 * W ^ 2) := by positivity
  have heq : (π / 8640) *
      (-(t ^ 2) * ((E2 z * E₄ z - E₆ z).re ^ 2 / (U ^ 2 * V ^ 2 * W ^ 2 / 256))) +
      (1 / (240 * π)) * (t ^ 2 * (128 * U * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) /
        (V ^ 2 * W ^ 2))) =
      t ^ 2 * (4608 * U ^ 3 * (2 * U ^ 2 + 5 * U * W + 5 * W ^ 2) -
        256 * π ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2) / (8640 * π * (U ^ 2 * V ^ 2 * W ^ 2)) := by
    have hpi0 : π ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [heq]
  exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) hden_pos.le

private lemma A_ghat_nonneg_of_ge (t : ℝ) (ht : 0 < t) (ht_ge : 6 / 5 ≤ t) :
    0 ≤ (π / 8640) * (-(t ^ 2) * (phi0 (imPt t⁻¹ (inv_pos.mpr ht))).re) +
      (1 / (240 * π)) * (psiS (imPt t ht)).re := by
  have hpi_lo : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
  have hpi_hi : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hs : 5 / 6 ≤ t := by linarith
  set z : ℍ := imPt t ht
  set a : ℝ := Real.exp (-π * t)
  set q : ℝ := a ^ 2
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_lt : a < 231 / 10000 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_neg_six_pi_div_five_lt
  have hq_eq : q = Real.exp (-2 * π * t) := by
    simp only [q, a]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hq_pos : 0 < q := by positivity
  have hq_lt : q < 534 / 1000000 := by
    have hp := pow_le_pow_left₀ ha_pos.le ha_lt.le 2
    norm_num at hp; linarith
  have h2 := theta2_imPt_ge t ht
  have h3 := theta3_imPt_ge t ht
  have h4 : (theta4 z).im = 0 ∧ 1 - 2 * a - 3 * a ^ 2 ≤ (theta4 z).re ∧ (theta4 z).re ≤ 1 :=
    theta4_imPt_bounds hs
  have hΔ := discriminant_imPt_pos t ht
  set U : ℝ := (theta2 z).re ^ 4
  set V : ℝ := (theta3 z).re ^ 4
  set W : ℝ := (theta4 z).re ^ 4
  have h2_pos : 0 < (theta2 z).re := lt_of_lt_of_le (by positivity) h2.2
  have h3_pos : 0 < (theta3 z).re := lt_of_lt_of_le (by positivity) h3.2
  have h4_pos : 0 < (theta4 z).re := by nlinarith [h4.2.1]
  have hU_lo : 16 * a ≤ U := by
    have hp : (2 * Real.exp (-π * t / 4)) ^ 4 ≤ (theta2 z).re ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2.2 4
    have heq : (2 * Real.exp (-π * t / 4)) ^ 4 = 16 * a := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : (4 : ℕ) * (-π * t / 4) = -π * t := by push_cast; ring
      rw [harg, show (2 : ℝ) ^ 4 = 16 by norm_num]
    linarith only [hp, heq]
  have hU_hi : U ≤ 65 / 4 * a := by
    have hdiv := norm_theta2_div_two_exp_sub_one_le_of_half_le (z := z) (by rw [imPt_im]; linarith)
    rw [imPt_im, ← hq_eq] at hdiv
    have hexp : cexp (π * I * (z : ℂ) / 4) = ((Real.exp (-π * t / 4) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; simp only [z, coe_imPt]; push_cast; ring_nf
      simp only [Complex.I_sq]; ring
    rw [hexp] at hdiv
    have h2_le : (theta2 z).re ≤ 2 * Real.exp (-π * t / 4) * (1 + 2 * q) := by
      have htri := norm_add_le (theta2 z / (2 * ((Real.exp (-π * t / 4) : ℝ) : ℂ)) - 1) 1
      simp only [sub_add_cancel, norm_one] at htri
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at htri
      have hge : ‖theta2 z‖ ≤ (1 + 2 * q) * (2 * Real.exp (-π * t / 4)) := by
        have hle : ‖theta2 z‖ / (2 * Real.exp (-π * t / 4)) ≤ 1 + 2 * q := by
          linarith only [htri, hdiv]
        exact (div_le_iff₀ (by positivity : 0 < 2 * Real.exp (-π * t / 4))).mp hle
      exact (Complex.re_le_norm _).trans (by linarith only [hge])
    have hp : U ≤ (2 * Real.exp (-π * t / 4) * (1 + 2 * q)) ^ 4 :=
      pow_le_pow_left₀ h2_pos.le h2_le 4
    have heq : (2 * Real.exp (-π * t / 4) * (1 + 2 * q)) ^ 4 = 16 * a * (1 + 2 * q) ^ 4 := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
      have harg : (4 : ℕ) * (-π * t / 4) = -π * t := by push_cast; ring
      rw [harg, show (2 : ℝ) ^ 4 = 16 by norm_num]
    have hq4 : (1 + 2 * q) ^ 4 ≤ 65 / 64 := by
      have h2' : (1 + 2 * q) ^ 2 ≤ 1003 / 1000 := by
        have := pow_le_pow_left₀ (by positivity)
          (show 1 + 2 * q ≤ 10011 / 10000 by linarith only [hq_lt]) 2
        norm_num at this ⊢; linarith only [this]
      have h4' := pow_le_pow_left₀ (by positivity) h2' 2
      have hpow4 : (1 + 2 * q) ^ 4 = ((1 + 2 * q) ^ 2) ^ 2 := by ring
      rw [hpow4]; norm_num at h4' ⊢; linarith only [h4']
    rw [heq] at hp
    have hm : 16 * a * (1 + 2 * q) ^ 4 ≤ 16 * a * (65 / 64) :=
      mul_le_mul_of_nonneg_left hq4 (by positivity)
    linarith only [hp, hm]
  have hW_hi : W ≤ 1 := pow_le_one₀ h4_pos.le h4.2.2
  have hW_lo : 1 - 8 * a ≤ W := by
    have ha2 : a ^ 2 ≤ (231 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ ha_pos.le ha_lt.le 2
    have hsq1 : 1 - 4 * a - 2 * a ^ 2 ≤ (1 - 2 * a - 3 * a ^ 2) ^ 2 := by
      have hid : (1 - 2 * a - 3 * a ^ 2) ^ 2 - (1 - 4 * a - 2 * a ^ 2) =
          a ^ 2 * (12 * a + 9 * a ^ 2) := by ring
      have hnn : 0 ≤ a ^ 2 * (12 * a + 9 * a ^ 2) := by positivity
      linarith only [hid, hnn]
    have hsq2 : 1 - 8 * a ≤ (1 - 4 * a - 2 * a ^ 2) ^ 2 := by
      have hid : (1 - 4 * a - 2 * a ^ 2) ^ 2 - (1 - 8 * a) =
          a ^ 2 * (12 + 16 * a + 4 * a ^ 2) := by ring
      have hnn : 0 ≤ a ^ 2 * (12 + 16 * a + 4 * a ^ 2) := by positivity
      linarith only [hid, hnn]
    have h2' : 1 - 4 * a - 2 * a ^ 2 ≤ (theta4 z).re ^ 2 := by
      have hnn : 0 ≤ 1 - 2 * a - 3 * a ^ 2 := by norm_num at ha2; linarith only [ha_lt, ha2]
      have hp := pow_le_pow_left₀ hnn h4.2.1 2
      linarith only [hsq1, hp]
    have h4' : (1 - 4 * a - 2 * a ^ 2) ^ 2 ≤ ((theta4 z).re ^ 2) ^ 2 := by
      have hnn : 0 ≤ 1 - 4 * a - 2 * a ^ 2 := by norm_num at ha2; linarith only [ha_lt, ha2]
      exact pow_le_pow_left₀ hnn h2' 2
    have hW4 : W = ((theta4 z).re ^ 2) ^ 2 := by simp only [W]; ring
    linarith only [hsq2, h4', hW4]
  have h2c : theta2 z = ((theta2 z).re : ℂ) := Complex.ext rfl h2.1
  have h3c : theta3 z = ((theta3 z).re : ℂ) := Complex.ext rfl h3.1
  have h4c : theta4 z = ((theta4 z).re : ℂ) := Complex.ext rfl h4.1
  have hV_eq : V = U + W := by
    have hj := jacobi_abstruse_identity z
    rw [h2c, h3c, h4c] at hj
    exact_mod_cast hj
  have hVW_nonneg : 0 ≤ (V + W) / 2 - 1 := by rw [hV_eq]; linarith only [hU_lo, hW_lo]
  have hT1 : -752 * q ≤ (ModularForm.discriminant z * (psiS z - phiM4 z)).re := by
    have hre : (ModularForm.discriminant z * (psiS z - phiM4 z)).re =
        W ^ 4 * ((V + W) / 2 - 1) + 2 * U * W ^ 3 * (W - 1) +
          U ^ 2 * W ^ 2 * (5 / 2 * W - 3) - 2 * U ^ 3 * W - U ^ 4 := by
      have hd := discriminant_mul_psiS_sub_phiM4 z
      rw [h2c, h3c, h4c] at hd
      have heq : ModularForm.discriminant z * (psiS z - phiM4 z) =
          (((W ^ 4 * ((V + W) / 2 - 1) + 2 * U * W ^ 3 * (W - 1) +
            U ^ 2 * W ^ 2 * (5 / 2 * W - 3) - 2 * U ^ 3 * W - U ^ 4 : ℝ)) : ℂ) := by
        rw [hd]; simp only [U, V, W]; push_cast; ring
      rw [heq, Complex.ofReal_re]
    rw [hre]
    have hW_nn : 0 ≤ W := by positivity
    have hU_nn : 0 ≤ U := by positivity
    have hW2_le1 : W ^ 2 ≤ 1 := pow_le_one₀ hW_nn hW_hi
    have hW3_le1 : W ^ 3 ≤ 1 := pow_le_one₀ hW_nn hW_hi
    have hU2_hi : U ^ 2 ≤ 265 * q := by
      have hp := pow_le_pow_left₀ hU_nn hU_hi 2
      have hnum : (65 / 4 : ℝ) ^ 2 ≤ 265 := by norm_num
      have hmul : (65 / 4 * a) ^ 2 = (65 / 4) ^ 2 * q := by simp only [q]; ring
      rw [hmul] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right hnum hq_pos.le)
    have hU3_hi : U ^ 3 ≤ 4300 * (a * q) := by
      have hp := pow_le_pow_left₀ hU_nn hU_hi 3
      have hnum : (65 / 4 : ℝ) ^ 3 ≤ 4300 := by norm_num
      have hmul : (65 / 4 * a) ^ 3 = (65 / 4) ^ 3 * (a * q) := by simp only [q]; ring
      rw [hmul] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right hnum (by positivity))
    have hU4_hi : U ^ 4 ≤ 70000 * q ^ 2 := by
      have hp := pow_le_pow_left₀ hU_nn hU_hi 4
      have hnum : (65 / 4 : ℝ) ^ 4 ≤ 70000 := by norm_num
      have hmul : (65 / 4 * a) ^ 4 = (65 / 4) ^ 4 * q ^ 2 := by simp only [q]; ring
      rw [hmul] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right hnum (sq_nonneg q))
    have hb1 : 0 ≤ W ^ 4 * ((V + W) / 2 - 1) := mul_nonneg (by positivity) hVW_nonneg
    have hb2 : -260 * q ≤ 2 * U * W ^ 3 * (W - 1) := by
      have h1 : 1 - W ≤ 8 * a := by linarith only [hW_lo]
      have h2' : 0 ≤ 1 - W := by linarith only [hW_hi]
      have h3' : 2 * U * W ^ 3 ≤ 65 / 2 * a := by
        have h2U : 2 * U ≤ 65 / 2 * a := by linarith only [hU_hi]
        have hm := mul_le_mul h2U hW3_le1 (by positivity) (by positivity)
        linarith only [hm]
      have hprod := mul_le_mul h3' h1 h2' (by positivity)
      have heq : 65 / 2 * a * (8 * a) = 260 * q := by simp only [q]; ring
      have heq2 : -(2 * U * W ^ 3 * (W - 1)) = 2 * U * W ^ 3 * (1 - W) := by ring
      linarith only [hprod, heq, heq2]
    have hb3 : (-133 - 5300 * a) * q ≤ U ^ 2 * W ^ 2 * (5 / 2 * W - 3) := by
      have h1 : 3 - 5 / 2 * W ≤ 1 / 2 + 20 * a := by linarith only [hW_lo]
      have h2' : 0 ≤ 3 - 5 / 2 * W := by linarith only [hW_hi]
      have h3' : U ^ 2 * W ^ 2 ≤ 265 * q := by
        have hm := mul_le_mul hU2_hi hW2_le1 (by positivity) (by positivity)
        linarith only [hm]
      have hprod := mul_le_mul h3' h1 h2' (by positivity)
      have hnum : 265 * q * (1 / 2 + 20 * a) ≤ (133 + 5300 * a) * q := by
        have hid : (133 + 5300 * a) * q - 265 * q * (1 / 2 + 20 * a) = q / 2 := by ring
        linarith only [hid, hq_pos]
      have heq3 : -(U ^ 2 * W ^ 2 * (5 / 2 * W - 3)) = U ^ 2 * W ^ 2 * (3 - 5 / 2 * W) := by ring
      have heq3' : -((-133 - 5300 * a) * q) = (133 + 5300 * a) * q := by ring
      linarith only [hprod, hnum, heq3, heq3']
    have hb4 : -8600 * a * q ≤ -(2 * U ^ 3 * W) := by
      have hm := mul_le_mul hU3_hi hW_hi hW_nn (by positivity)
      have heq4 : 2 * (4300 * (a * q) * 1) = 8600 * a * q := by ring
      linarith only [hm, heq4]
    have hb5 : -70000 * q ^ 2 ≤ -(U ^ 4) := by linarith only [hU4_hi]
    have ha_b : (-133 - 5300 * a) * q - 8600 * a * q ≥ (-133 - 13900 * (231 / 10000)) * q := by
      have h1 : 13900 * a ≤ 13900 * (231 / 10000) := by linarith only [ha_lt]
      have hm := mul_le_mul_of_nonneg_right h1 hq_pos.le
      have hid : ((-133 - 5300 * a) * q - 8600 * a * q) -
          (-133 - 13900 * (231 / 10000)) * q =
          13900 * (231 / 10000) * q - 13900 * a * q := by ring
      linarith only [hm, hid]
    have hq_b : -70000 * q ^ 2 ≥ -70000 * (534 / 1000000) * q := by
      have hm := mul_le_mul_of_nonneg_right
        (show 70000 * q ≤ 70000 * (534 / 1000000) by linarith only [hq_lt]) hq_pos.le
      have hid : 70000 * q * q = 70000 * q ^ 2 := by ring
      linarith only [hm, hid]
    have htot : (-260 + (-133 - 13900 * (231 / 10000)) - 70000 * (534 / 1000000) : ℝ) ≥ -752 := by
      norm_num
    have hmul_tot := mul_le_mul_of_nonneg_right htot hq_pos.le
    have hid_tot : (-260 + (-133 - 13900 * (231 / 10000)) - 70000 * (534 / 1000000)) * q =
        -260 * q + (-133 - 13900 * (231 / 10000)) * q - 70000 * (534 / 1000000) * q := by ring
    linarith only [hb1, hb2, hb3, hb4, hb5, ha_b, hq_b, hmul_tot, hid_tot]
  have hE : 720 * q ≤ (E2 z * E₄ z - E₆ z).re ∧
      (E2 z * E₄ z - E₆ z).re ≤ (720 + 12960 * q + 800000 * q ^ 2) * q := by
    have h := E2_mul_E4_sub_E6_imPt_bounds hs
    dsimp only at h
    rw [← hq_eq] at h
    exact h
  have hE_lo : 720 * q ≤ (E2 z * E₄ z - E₆ z).re := hE.1
  have hE_hi : (E2 z * E₄ z - E₆ z).re ≤ 730 * q := by
    have h1 : 720 + 12960 * q + 800000 * q ^ 2 ≤ 730 := by
      have hq2 : q ^ 2 ≤ (534 / 1000000 : ℝ) ^ 2 := pow_le_pow_left₀ hq_pos.le hq_lt.le 2
      norm_num at hq2; linarith only [hq_lt, hq2]
    exact hE.2.trans (mul_le_mul_of_nonneg_right h1 hq_pos.le)
  have hE4_ge : 1 ≤ (E₄ z).re := E₄_imPt_ge_one hs
  have hT2 : 904 * q ≤ (π / 3) * t * (E₄ z).re * (E2 z * E₄ z - E₆ z).re := by
    have h1' : 31415 / 10000 / 3 * (6 / 5) ≤ π / 3 * t :=
      mul_le_mul (by linarith only [hpi_lo]) ht_ge (by norm_num) (by positivity)
    have h2' : 720 * q ≤ (E₄ z).re * (E2 z * E₄ z - E₆ z).re := by
      have hm := mul_le_mul hE4_ge hE_lo (by positivity) (by linarith only [hE4_ge])
      linarith only [hm]
    have h3' := mul_le_mul h1' h2' (by positivity) (by positivity)
    have hnum : (904 : ℝ) ≤ 31415 / 10000 / 3 * (6 / 5) * 720 := by norm_num
    have h4' := mul_le_mul_of_nonneg_right hnum hq_pos.le
    have heq_l : 31415 / 10000 / 3 * (6 / 5) * (720 * q) =
        31415 / 10000 / 3 * (6 / 5) * 720 * q := by ring
    have heq_r : π / 3 * t * ((E₄ z).re * (E2 z * E₄ z - E₆ z).re) =
        (π / 3) * t * (E₄ z).re * (E2 z * E₄ z - E₆ z).re := by ring
    linarith only [h3', h4', heq_l, heq_r]
  have ht2q : t ^ 2 * q ≤ (6 / 5) ^ 2 * (534 / 1000000) := by
    set u : ℝ := t - 6 / 5
    have hu : 0 ≤ u := by simp only [u]; linarith only [ht_ge]
    have hexp_ge : (1 + (5 / 6) * u) ^ 2 ≤ Real.exp (2 * π * u) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := 2 * π * u) (by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      have hpi3 : (3 : ℝ) ≤ π := by linarith only [hpi_lo]
      have h1 : 1 + 6 * u + 18 * u ^ 2 ≤ 1 + 2 * π * u + (2 * π * u) ^ 2 / 2 := by
        have ha1 : 6 * u ≤ 2 * π * u :=
          mul_le_mul_of_nonneg_right (by linarith only [hpi3]) hu
        have ha2 : 36 * u ^ 2 ≤ (2 * π * u) ^ 2 := by
          have hp := pow_le_pow_left₀ (by positivity) ha1 2
          have hsq : (6 * u) ^ 2 = 36 * u ^ 2 := by ring
          linarith only [hp, hsq]
        linarith only [ha1, ha2]
      have hid : (1 + 6 * u + 18 * u ^ 2) - (1 + (5 / 6) * u) ^ 2 =
          (13 / 3) * u + (623 / 36) * u ^ 2 := by ring
      have hnn : 0 ≤ (13 / 3) * u + (623 / 36) * u ^ 2 := by positivity
      linarith only [hsum, h1, hid, hnn]
    have htsq : t ^ 2 ≤ (6 / 5) ^ 2 * Real.exp (2 * π * u) := by
      have ht_eq : t = (6 / 5) * (1 + (5 / 6) * u) := by simp only [u]; ring
      rw [ht_eq, mul_pow]; gcongr
    have hq_split : Real.exp (2 * π * u) * q = Real.exp (-6 * π / 5) ^ 2 := by
      rw [hq_eq, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; simp only [u]; push_cast; ring
    have hbase : Real.exp (-6 * π / 5) ^ 2 ≤ 534 / 1000000 := by
      have hlt := exp_neg_six_pi_div_five_lt
      have hp := pow_le_pow_left₀ (Real.exp_pos _).le hlt.le 2
      norm_num at hp ⊢; linarith only [hp]
    calc t ^ 2 * q ≤ ((6 / 5) ^ 2 * Real.exp (2 * π * u)) * q := by gcongr
      _ = (6 / 5) ^ 2 * (Real.exp (2 * π * u) * q) := by ring
      _ = (6 / 5) ^ 2 * Real.exp (-6 * π / 5) ^ 2 := by rw [hq_split]
      _ ≤ (6 / 5) ^ 2 * (534 / 1000000) := by gcongr
  have hT3 : -113 * q ≤ -(π ^ 2 / 36 * t ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2) := by
    have hE2_le : (E2 z * E₄ z - E₆ z).re ^ 2 ≤ (730 * q) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hE_lo, hq_pos]) hE_hi 2
    have hpi2 : π ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
    have hmul : π ^ 2 / 36 * t ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2 ≤
        ((31416 / 10000) ^ 2 / 36) * 730 ^ 2 * (t ^ 2 * q) * q := by
      calc π ^ 2 / 36 * t ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2
          ≤ (31416 / 10000) ^ 2 / 36 * t ^ 2 * (730 * q) ^ 2 := by gcongr
        _ = ((31416 / 10000) ^ 2 / 36) * 730 ^ 2 * (t ^ 2 * q) * q := by ring
    have hnum : ((31416 / 10000 : ℝ) ^ 2 / 36) * 730 ^ 2 * (t ^ 2 * q) ≤ 113 := by
      have h1 := mul_le_mul_of_nonneg_left ht2q
        (by norm_num : (0 : ℝ) ≤ ((31416 / 10000 : ℝ) ^ 2 / 36) * 730 ^ 2)
      norm_num at h1 ⊢; linarith only [h1]
    have hprod := mul_le_mul_of_nonneg_right hnum hq_pos.le
    linarith only [hmul, hprod]
  have hS : ModularGroup.S • z = imPt t⁻¹ (inv_pos.mpr ht) := by
    apply UpperHalfPlane.ext
    simp only [z, UpperHalfPlane.modular_S_smul, coe_imPt]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast; field_simp; simp [Complex.I_sq]
  have hdecomp : 240 * π * (ModularForm.discriminant z).re *
      ((π / 8640) * (-(t ^ 2) * (phi0 (imPt t⁻¹ (inv_pos.mpr ht))).re) +
        (1 / (240 * π)) * (psiS z).re) =
      (ModularForm.discriminant z * (psiS z - phiM4 z)).re +
        (π / 3) * t * (E₄ z).re * (E2 z * E₄ z - E₆ z).re -
        π ^ 2 / 36 * t ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2 := by
    have hphiS := z_sq_mul_phi0_S_smul z
    rw [hS] at hphiS
    have hΔ_ne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz_coe : (z : ℂ) = I * (t : ℂ) := rfl
    have hC_id : (240 * (π : ℂ) * ModularForm.discriminant z) *
        (((π / 8640 : ℝ) : ℂ) * (-(t : ℂ) ^ 2 * phi0 (imPt t⁻¹ (inv_pos.mpr ht))) +
          ((1 / (240 * π) : ℝ) : ℂ) * psiS z) =
        ModularForm.discriminant z * (psiS z - phiM4 z) +
          ((π / 3 : ℝ) : ℂ) * (t : ℂ) * E₄ z * (E2 z * E₄ z - E₆ z) -
          ((π ^ 2 / 36 : ℝ) : ℂ) * (t : ℂ) ^ 2 * (E2 z * E₄ z - E₆ z) ^ 2 := by
      have hsq : -(t : ℂ) ^ 2 * phi0 (imPt t⁻¹ (inv_pos.mpr ht)) =
          (z : ℂ) ^ 2 * phi0 (imPt t⁻¹ (inv_pos.mpr ht)) := by
        rw [hz_coe]; ring_nf; simp only [Complex.I_sq]; ring
      rw [hsq, hphiS, hz_coe]
      have hΔφ0 : ModularForm.discriminant z * phi0 z = (E2 z * E₄ z - E₆ z) ^ 2 := by
        unfold phi0; exact mul_div_cancel₀ _ hΔ_ne
      have hΔφ2 : ModularForm.discriminant z * phiM2 z = E₄ z * (E2 z * E₄ z - E₆ z) := by
        unfold phiM2; exact mul_div_cancel₀ _ hΔ_ne
      push_cast
      have h1 : (240 * (π : ℂ) * ModularForm.discriminant z) *
          ((π : ℂ) / 8640 * ((I * (t : ℂ)) ^ 2 * phi0 z -
            12 * I / (π : ℂ) * (I * (t : ℂ)) * phiM2 z - 36 / (π : ℂ) ^ 2 * phiM4 z) +
            1 / (240 * (π : ℂ)) * psiS z) =
          ModularForm.discriminant z * (psiS z - phiM4 z) +
            ((π : ℂ) / 3) * (t : ℂ) * (ModularForm.discriminant z * phiM2 z) -
            ((π : ℂ) ^ 2 / 36) * (t : ℂ) ^ 2 * (ModularForm.discriminant z * phi0 z) := by
        field_simp; ring_nf; simp only [Complex.I_sq]; ring
      rw [h1, hΔφ0, hΔφ2]; ring
    have hre_id := congrArg Complex.re hC_id
    have hE2 := im_eq_zero_of_negConj_eq E2_negConj t ht
    have hE4 := im_eq_zero_of_negConj_eq E₄_negConj t ht
    have hE6 := im_eq_zero_of_negConj_eq E₆_negConj t ht
    have hphi_im := (phi0_imPt_nonneg t⁻¹ (inv_pos.mpr ht)).1
    have hpsi_im := (psiS_imPt_pos t ht).1
    have hnum_im : (E2 z * E₄ z - E₆ z).im = 0 := by
      rw [Complex.sub_im, Complex.mul_im]
      change (E2 (imPt t ht)).re * (E₄ (imPt t ht)).im +
          (E2 (imPt t ht)).im * (E₄ (imPt t ht)).re - (E₆ (imPt t ht)).im = 0
      rw [hE2, hE4, hE6]; ring
    have hΔ_c : ModularForm.discriminant z = (((ModularForm.discriminant z).re : ℝ) : ℂ) :=
      Complex.ext rfl hΔ.1
    have hphi_c : phi0 (imPt t⁻¹ (inv_pos.mpr ht)) =
        (((phi0 (imPt t⁻¹ (inv_pos.mpr ht))).re : ℝ) : ℂ) :=
      Complex.ext rfl hphi_im
    have hpsi_c : psiS z = (((psiS z).re : ℝ) : ℂ) := Complex.ext rfl hpsi_im
    have hE4_c : E₄ z = (((E₄ z).re : ℝ) : ℂ) := Complex.ext rfl hE4
    have hnum_c : E2 z * E₄ z - E₆ z = (((E2 z * E₄ z - E₆ z).re : ℝ) : ℂ) :=
      Complex.ext rfl hnum_im
    have hL : (240 * (π : ℂ) * ModularForm.discriminant z *
        (((π / 8640 : ℝ) : ℂ) * (-(t : ℂ) ^ 2 * phi0 (imPt t⁻¹ (inv_pos.mpr ht))) +
          ((1 / (240 * π) : ℝ) : ℂ) * psiS z)).re =
        240 * π * (ModularForm.discriminant z).re *
          ((π / 8640) * (-(t ^ 2) * (phi0 (imPt t⁻¹ (inv_pos.mpr ht))).re) +
            (1 / (240 * π)) * (psiS z).re) := by
      rw [hΔ_c, hphi_c, hpsi_c]; norm_cast
    have hR : (ModularForm.discriminant z * (psiS z - phiM4 z) +
        ((π / 3 : ℝ) : ℂ) * (t : ℂ) * E₄ z * (E2 z * E₄ z - E₆ z) -
        ((π ^ 2 / 36 : ℝ) : ℂ) * (t : ℂ) ^ 2 * (E2 z * E₄ z - E₆ z) ^ 2).re =
        (ModularForm.discriminant z * (psiS z - phiM4 z)).re +
          (π / 3) * t * (E₄ z).re * (E2 z * E₄ z - E₆ z).re -
          π ^ 2 / 36 * t ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2 := by
      rw [Complex.sub_re, Complex.add_re]
      have hr1 : (((π / 3 : ℝ) : ℂ) * (t : ℂ) * E₄ z * (E2 z * E₄ z - E₆ z)).re =
          (π / 3) * t * (E₄ z).re * (E2 z * E₄ z - E₆ z).re := by
        calc (((π / 3 : ℝ) : ℂ) * (t : ℂ) * E₄ z * (E2 z * E₄ z - E₆ z)).re
            = (((π / 3 : ℝ) : ℂ) * (t : ℂ) * ((E₄ z).re : ℂ) *
                ((E2 z * E₄ z - E₆ z).re : ℂ)).re := by rw [← hE4_c, ← hnum_c]
          _ = (π / 3) * t * (E₄ z).re * (E2 z * E₄ z - E₆ z).re := by norm_cast
      have hr2 : (((π ^ 2 / 36 : ℝ) : ℂ) * (t : ℂ) ^ 2 * (E2 z * E₄ z - E₆ z) ^ 2).re =
          π ^ 2 / 36 * t ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2 := by
        calc (((π ^ 2 / 36 : ℝ) : ℂ) * (t : ℂ) ^ 2 * (E2 z * E₄ z - E₆ z) ^ 2).re
            = (((π ^ 2 / 36 : ℝ) : ℂ) * (t : ℂ) ^ 2 *
                ((E2 z * E₄ z - E₆ z).re : ℂ) ^ 2).re := by rw [← hnum_c]
          _ = π ^ 2 / 36 * t ^ 2 * (E2 z * E₄ z - E₆ z).re ^ 2 := by norm_cast
      rw [hr1, hr2]
    linarith only [hre_id, hL, hR]
  have hfac_pos : 0 < 240 * π * (ModularForm.discriminant z).re := by
    have := hΔ.2; positivity
  have hsum_nn : 0 ≤ 240 * π * (ModularForm.discriminant z).re *
      ((π / 8640) * (-(t ^ 2) * (phi0 (imPt t⁻¹ (inv_pos.mpr ht))).re) +
        (1 / (240 * π)) * (psiS z).re) := by
    rw [hdecomp]; linarith only [hT1, hT2, hT3, hq_pos]
  exact nonneg_of_mul_nonneg_right hsum_nn hfac_pos

private lemma A_ghat_nonneg (t : ℝ) (ht : 0 < t) :
    0 ≤ (π / 8640) * (-(t ^ 2) * (phi0 (imPt t⁻¹ (inv_pos.mpr ht))).re) +
      (1 / (240 * π)) * (psiS (imPt t ht)).re := by
  by_cases hcase : t ≤ 6 / 5
  · exact A_ghat_nonneg_of_le t ht hcase
  · exact A_ghat_nonneg_of_ge t ht (le_of_not_ge hcase)

/-- Real-valuedness of `ĝ(ξ)` for all `ξ ∈ ℝ⁸`. -/
theorem fourier_magicFunction_im_eq_zero (ξ : E8) :
    (𝓕 (fun x : E8 => (magicFunction x : ℂ)) ξ).im = 0 := by
  rw [fourier_magicFunction, Complex.ofReal_im]

/-- Nonnegativity `ĝ(ξ) ≥ 0` of the Fourier transform of Viazovska's magic function everywhere. -/
theorem fourier_magicFunction_re_nonneg (ξ : E8) :
    0 ≤ (𝓕 (fun x : E8 => (magicFunction x : ℂ)) ξ).re := by
  by_cases hξ : ξ = 0
  · rw [hξ, fourier_magicFunction_zero]; simp
  · rw [fourier_magicFunction_eq_laplace hξ]
    have hfac : 0 ≤ 4 * Real.sin (π * ‖ξ‖ ^ 2 / 2) ^ 2 := by positivity
    refine mul_nonneg hfac (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    rw [← Complex.ofReal_inv, ofComplex_eq_mk_of_im_pos (by simpa using hinv_pos),
      ofComplex_eq_mk_of_im_pos (by simpa using ht)]
    exact mul_nonneg (A_ghat_nonneg t ht) (Real.exp_pos _).le

/-- Viazovska's Theorem 3 (2017): existence of a radial real Schwartz function `f` on `ℝ⁸`
satisfying the Cohn–Elkies criteria for radius `r = √2` (`E₈` sphere packing optimality). -/
theorem exists_cohnElkiesFunction_dimEight :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℝ,
      (∀ x y, ‖x‖ = ‖y‖ → f x = f y) ∧ f 0 = 1 ∧ 𝓕 (fun x => (f x : ℂ)) 0 = 1 ∧
        (∀ x, Real.sqrt 2 ≤ ‖x‖ → f x ≤ 0) ∧
        ∀ ξ, (𝓕 (fun x => (f x : ℂ)) ξ).im = 0 ∧ 0 ≤ (𝓕 (fun x => (f x : ℂ)) ξ).re :=
  ⟨magicFunction, magicFunction_radial, magicFunction_zero, fourier_magicFunction_zero,
    fun _ hx => magicFunction_nonpos_of_sqrt_two_le hx,
    fun ξ => ⟨fourier_magicFunction_im_eq_zero ξ, fourier_magicFunction_re_nonneg ξ⟩⟩

end

end MathlibExt.Analysis.Fourier.ViazovskaDimEight
