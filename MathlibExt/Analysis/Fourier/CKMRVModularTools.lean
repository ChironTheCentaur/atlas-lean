/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ViazovskaDimEightEigenfuncs
public import MathlibExt.Analysis.Fourier.CKMRVContourTools
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Modular-function infrastructure for CKMRV radial Fourier interpolation

This file constructs the dimension-independent modular-function machinery shared by the
dimension-8 and dimension-24 CKMRV Fourier interpolation proofs:
- `SL(2, ℤ)` slash laws, holomorphy, derivatives, and uniform `{Im z ≥ 1/2}` bounds for
  `theta2`, `theta3`, `theta4`, `E2`, `E₄`, `E₆`, `Δ`, and `psi0`;
- the modular `j`-invariant `jInv`, Legendre lambda `lambda`, and `K2`, with their identities,
  derivatives, and cusp growth;
- the holomorphic logarithms `L = log λ` and `L_S = log(1 - λ)` with their shift laws,
  reflection symmetries, and exponential decay bounds;
- orbit separation `jInv_eq_iff`, `K2_eq_imp_orbit`, and zero-free regions for `E₄` and `E₆`.
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open MathlibExt.Analysis.Fourier.ViazovskaDimEight hiding imPt
open MathlibExt.Analysis.Fourier.CKMRVContourTools
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVModularTools

@[expose] public section

/-! ### Section 1: `SL(2, ℤ)` slash laws, holomorphy, and uniform `{Im z ≥ 1/2}` bounds -/

/-- Full `SL(2, ℤ)` transformation law for `E₄`. -/
theorem E₄_smul (γ : SL(2, ℤ)) (z : ℍ) : E₄ (γ • z) = denom γ z ^ 4 * E₄ z := by
  have h := congrFun (SlashInvariantForm.slash_action_eqn E₄ _
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)) z
  change (⇑E₄ ∣[(4 : ℤ)] γ) z = E₄ z at h
  rw [SL_slash_apply] at h
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  have hmul := congrArg (fun w => w * denom γ z ^ 4) h
  simp only [zpow_neg, zpow_ofNat, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hd), mul_one] at hmul
  rw [hmul, mul_comm]

/-- Full `SL(2, ℤ)` transformation law for `E₆`. -/
theorem E₆_smul (γ : SL(2, ℤ)) (z : ℍ) : E₆ (γ • z) = denom γ z ^ 6 * E₆ z := by
  have h := congrFun (SlashInvariantForm.slash_action_eqn E₆ _
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)) z
  change (⇑E₆ ∣[(6 : ℤ)] γ) z = E₆ z at h
  rw [SL_slash_apply] at h
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  have hmul := congrArg (fun w => w * denom γ z ^ 6) h
  simp only [zpow_neg, zpow_ofNat, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hd), mul_one] at hmul
  rw [hmul, mul_comm]

/-- Full `SL(2, ℤ)` transformation law for `Δ`. -/
theorem discriminant_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (γ • z) = denom γ z ^ 12 * ModularForm.discriminant z := by
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq,
    E₄_smul, E₆_smul]
  ring

/-- `theta3 ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_theta3 : DifferentiableOn ℂ (theta3 ∘ ofComplex) upperHalfPlaneSet := by
  refine DifferentiableOn.congr (f := jacobiTheta) ?_ ?_
  · intro w hw
    exact (differentiableAt_jacobiTheta hw).differentiableWithinAt
  · intro w hw
    simp [theta3, ofComplex_apply_of_im_pos hw]

/-- `theta4 ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_theta4 : DifferentiableOn ℂ (theta4 ∘ ofComplex) upperHalfPlaneSet := by
  refine DifferentiableOn.congr (f := fun w => jacobiTheta₂ (1 / 2 : ℂ) w) ?_ ?_
  · intro w hw
    exact (differentiableAt_jacobiTheta₂_snd (1 / 2 : ℂ) hw).differentiableWithinAt
  · intro w hw
    simp [theta4, ofComplex_apply_of_im_pos hw]

/-- `theta2 ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_theta2 : DifferentiableOn ℂ (theta2 ∘ ofComplex) upperHalfPlaneSet := by
  refine DifferentiableOn.congr
      (f := fun w => cexp (π * I * w / 4) * jacobiTheta₂ (w / 2) w) ?_ ?_
  · intro w hw
    have h1 : DifferentiableAt ℂ (fun u : ℂ => cexp (π * I * u / 4)) w := by fun_prop
    have h2 : DifferentiableAt ℂ (fun u : ℂ => jacobiTheta₂ (u / 2) u) w := by
      have hf := hasFDerivAt_jacobiTheta₂ (w / 2) hw
      have hdiv : HasFDerivAt (fun u : ℂ => u / 2)
          ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) w := by
        simpa [div_eq_inv_mul] using (hasFDerivAt_id w).const_mul (2 : ℂ)⁻¹
      have hg : HasFDerivAt (fun u : ℂ => (u / 2, u))
          (((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) w :=
        hdiv.prodMk (hasFDerivAt_id w)
      exact (HasFDerivAt.comp (f := fun u : ℂ => (u / 2, u)) w hf hg).differentiableAt
    exact (h1.mul h2).differentiableWithinAt
  · intro w hw
    simp [theta2, ofComplex_apply_of_im_pos hw]

/-- `E2 ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_E2 : DifferentiableOn ℂ (E2 ∘ ofComplex) upperHalfPlaneSet :=
  UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable

/-- `E₄ ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_E₄ : DifferentiableOn ℂ (E₄ ∘ ofComplex) upperHalfPlaneSet :=
  UpperHalfPlane.mdifferentiable_iff.mp E₄.holo'

/-- `E₆ ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_E₆ : DifferentiableOn ℂ (E₆ ∘ ofComplex) upperHalfPlaneSet :=
  UpperHalfPlane.mdifferentiable_iff.mp E₆.holo'

/-- `Δ ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_discriminant :
    DifferentiableOn ℂ (ModularForm.discriminant ∘ ofComplex) upperHalfPlaneSet :=
  UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'

/-- `psi0 ∘ ofComplex` is holomorphic on `upperHalfPlaneSet`. -/
theorem differentiableOn_psi0 : DifferentiableOn ℂ (psi0 ∘ ofComplex) upperHalfPlaneSet := by
  intro w hw
  have h3 := (differentiableOn_theta3 w hw).pow 4
  have h4 := (differentiableOn_theta4 w hw).pow 4
  have h2 := (differentiableOn_theta2 w hw).pow 8
  have hne : theta2 (ofComplex w) ^ 8 ≠ 0 := pow_ne_zero 8 (theta2_ne_zero _)
  exact ((h3.add h4).const_mul 128).div h2 hne

private lemma hasDerivAt_of_normalizedDeriv {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet)
    (hD : Derivative.normalizedDerivOfComplex f = g) (z : ℍ) :
    HasDerivAt (f ∘ ofComplex) (2 * π * I * g z) (z : ℂ) := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z : ℂ) :=
    hf.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hval := congrFun hD z
  simp only [Derivative.normalizedDerivOfComplex] at hval
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv (f ∘ ofComplex) (z : ℂ) = 2 * π * I * g z := by
    rw [← hval, mul_inv_cancel_left₀ h2pi]
  rw [← hderiv]
  exact hd.hasDerivAt

/-- Ramanujan's differential equation for `E₂`. -/
theorem hasDerivAt_E2 (z : ℍ) :
    HasDerivAt (E2 ∘ ofComplex) (2 * π * I * ((E2 z ^ 2 - E₄ z) / 12)) (z : ℂ) := by
  have h := hasDerivAt_of_normalizedDeriv differentiableOn_E2
    Derivative.normalizedDerivOfComplex_E₂ z
  simpa [div_eq_inv_mul] using h

/-- Ramanujan's differential equation for `E₄`. -/
theorem hasDerivAt_E₄ (z : ℍ) :
    HasDerivAt (E₄ ∘ ofComplex) (2 * π * I * ((E2 z * E₄ z - E₆ z) / 3)) (z : ℂ) := by
  have h := hasDerivAt_of_normalizedDeriv differentiableOn_E₄
    Derivative.normalizedDerivOfComplex_E₄ z
  simpa [div_eq_inv_mul] using h

/-- Ramanujan's differential equation for `E₆`. -/
theorem hasDerivAt_E₆ (z : ℍ) :
    HasDerivAt (E₆ ∘ ofComplex) (2 * π * I * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) (z : ℂ) := by
  have h := hasDerivAt_of_normalizedDeriv differentiableOn_E₆
    Derivative.normalizedDerivOfComplex_E₆ z
  simpa [div_eq_inv_mul] using h

/-- Logarithmic derivative of `Δ`. -/
theorem hasDerivAt_discriminant (z : ℍ) :
    HasDerivAt (ModularForm.discriminant ∘ ofComplex)
      (2 * π * I * (E2 z * ModularForm.discriminant z)) (z : ℂ) :=
  hasDerivAt_of_normalizedDeriv differentiableOn_discriminant
    ModularForm.normalizedDerivOfComplex_discriminant z

/-! #### Uniform `{Im z ≥ 1/2}` estimates -/

lemma exp_neg_pi_mul_lt_quarter_of_half_le {y : ℝ} (hy : 1 / 2 ≤ y) :
    Real.exp (-π * y) < 1 / 4 := by
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hexp : Real.exp (-π * y) ≤ Real.exp (-3 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hgt : (4 : ℝ) < Real.exp (3 / 2) := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    have he3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have he3sq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h16 : (16 : ℝ) < Real.exp (3 / 2) ^ 2 := by
      rw [he3sq, ← he3]; linarith [show (16 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlt : Real.exp (-3 / 2) < 1 / 4 := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hexp hlt

lemma exp_neg_two_pi_mul_lt_of_half_le {y : ℝ} (hy : 1 / 2 ≤ y) :
    Real.exp (-2 * π * y) < 1 / 16 := by
  have h1 := exp_neg_pi_mul_lt_quarter_of_half_le hy
  have hpos : 0 < Real.exp (-π * y) := Real.exp_pos _
  have hsq : Real.exp (-2 * π * y) = Real.exp (-π * y) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq]
  nlinarith

/-- Uniform `θ₃(z) - 1` estimate on `{Im z ≥ 1/2}`. -/
theorem norm_theta3_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta3 z - 1‖ ≤ 3 * Real.exp (-π * z.im) := by
  have ha_pos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
  have ha_lt : Real.exp (-π * z.im) < 1 / 4 := exp_neg_pi_mul_lt_quarter_of_half_le hz
  have hsum := hasSum_nat_jacobiTheta z.2
  have hsub : theta3 z - 1 = 2 * ∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1) ^ 2 * (z : ℂ)) := by
    have ht := hsum.tsum_eq
    change ∑' n : ℕ, cexp (π * I * ((n : ℂ) + 1) ^ 2 * (z : ℂ)) = (theta3 z - 1) / 2 at ht
    linear_combination -2 * ht
  rw [hsub, norm_mul, Complex.norm_ofNat]
  have hle : ∀ n : ℕ, ‖cexp (π * I * ((n : ℂ) + 1) ^ 2 * (z : ℂ))‖ ≤
      Real.exp (-π * z.im) ^ (n + 1) := by
    intro n
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hre : (π * I * ((n : ℂ) + 1) ^ 2 * (z : ℂ)).re = -π * ((n : ℝ) + 1) ^ 2 * z.im := by
      have : (π * I * ((n : ℂ) + 1) ^ 2 * (z : ℂ)) =
          ((π * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
    rw [hre]
    have hpi : 0 < π * z.im := mul_pos Real.pi_pos z.im_pos
    have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    push_cast; nlinarith
  have hgeom : Summable fun n : ℕ => Real.exp (-π * z.im) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one ha_pos.le (by linarith))
  have hns : Summable fun n : ℕ => ‖cexp (π * I * ((n : ℂ) + 1) ^ 2 * (z : ℂ))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hgeom
  have hts := (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hle hgeom)
  have hval : ∑' n : ℕ, Real.exp (-π * z.im) ^ (n + 1) =
      Real.exp (-π * z.im) / (1 - Real.exp (-π * z.im)) := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one ha_pos.le (by linarith)]
    ring
  rw [hval] at hts
  have hdiv : Real.exp (-π * z.im) / (1 - Real.exp (-π * z.im)) ≤
      (3 / 2) * Real.exp (-π * z.im) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Uniform `θ₄(z) - 1` estimate on `{Im z ≥ 1/2}`. -/
theorem norm_theta4_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta4 z - 1‖ ≤ 3 * Real.exp (-π * z.im) := by
  have hz' : 1 / 2 ≤ ((1 : ℝ) +ᵥ z).im := by simpa [UpperHalfPlane.vadd_im] using hz
  simpa [theta3_vadd_one, UpperHalfPlane.vadd_im] using norm_theta3_sub_one_le_of_half_le hz'

/-- Uniform upper and lower bounds on `‖θ₃(z)‖` for `Im z ≥ 1/2`. -/
theorem norm_theta3_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    1 / 4 ≤ ‖theta3 z‖ ∧ ‖theta3 z‖ ≤ 2 := by
  have h1 := norm_theta3_sub_one_le_of_half_le hz
  have ha := exp_neg_pi_mul_lt_quarter_of_half_le hz
  have hlow := norm_sub_norm_le (1 : ℂ) (theta3 z)
  rw [norm_one, norm_sub_rev] at hlow
  have hhi := norm_add_le (theta3 z - 1) 1
  simp only [sub_add_cancel, norm_one] at hhi
  constructor <;> linarith

/-- Uniform upper and lower bounds on `‖θ₄(z)‖` for `Im z ≥ 1/2`. -/
theorem norm_theta4_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    1 / 4 ≤ ‖theta4 z‖ ∧ ‖theta4 z‖ ≤ 2 := by
  have hz' : 1 / 2 ≤ ((1 : ℝ) +ᵥ z).im := by simpa [UpperHalfPlane.vadd_im] using hz
  simpa [theta3_vadd_one] using norm_theta3_bounds_of_half_le hz'

/-- Uniform `θ₂(z) / (2 exp(π i z / 4)) - 1` estimate on `{Im z ≥ 1/2}`. -/
theorem norm_theta2_div_two_exp_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)) - 1‖ ≤ 2 * Real.exp (-2 * π * z.im) := by
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hq_lt : Real.exp (-2 * π * z.im) < 1 / 16 := exp_neg_two_pi_mul_lt_of_half_le hz
  let f : ℤ → ℂ := fun n => cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ))
  have hf_norm : ∀ n : ℤ, ‖f n‖ = Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * z.im) := by
    intro n
    simp only [f, Complex.norm_exp]; congr 1
    have h1 : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (z : ℂ)) =
        ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hsum_pos : Summable fun n : ℕ => f n := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (Real.exp_pos (-π * z.im)).le
        (by linarith [exp_neg_pi_mul_lt_quarter_of_half_le hz])) fun n => ?_
    rw [hf_norm, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hpi : 0 < π * z.im := mul_pos Real.pi_pos z.im_pos
    have hsq : (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    push_cast; nlinarith
  have hneg_eq : ∀ n : ℕ, f (-(n + 1 : ℕ)) = f n := by
    intro n; simp only [f]; congr 2; push_cast; ring
  have hsum_int : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hsum_pos, ?_⟩
    rw [← summable_nat_add_iff 1]
    exact hsum_pos.congr fun n => (hneg_eq n).symm
  have htheta2_nat : theta2 z = 2 * ∑' n : ℕ, f n := by
    rw [theta2_eq_tsum]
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
  let g : ℕ → ℂ := fun n => cexp (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (z : ℂ))
  have hg_norm : ∀ n : ℕ, ‖g n‖ = Real.exp (-π * ((n : ℝ) * ((n : ℝ) + 1)) * z.im) := by
    intro n
    simp only [g, Complex.norm_exp]; congr 1
    have h1 : (π * I * ((n : ℂ) * ((n : ℂ) + 1)) * (z : ℂ)) =
        ((π * ((n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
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
    rw [htheta2_nat, mul_div_mul_left _ _ (two_ne_zero' ℂ), div_eq_inv_mul, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [f, g]
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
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
        rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Uniform upper and lower bounds on `‖θ₂(z)‖` for `Im z ≥ 1/2`. -/
theorem norm_theta2_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-π * z.im / 4) ≤ ‖theta2 z‖ ∧ ‖theta2 z‖ ≤ 3 * Real.exp (-π * z.im / 4) := by
  constructor
  · have h1 := norm_theta2_div_two_exp_sub_one_le_of_half_le hz
    have hq := exp_neg_two_pi_mul_lt_of_half_le hz
    have hge : 1 / 2 ≤ ‖theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (theta2 z / (2 * cexp (π * I * (z : ℂ) / 4)))
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hnorm_exp : ‖cexp (π * I * (z : ℂ) / 4)‖ = Real.exp (-π * z.im / 4) := by
      rw [Complex.norm_exp]; congr 1
      have : (π * I * (z : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
    rw [norm_div, norm_mul, Complex.norm_ofNat, hnorm_exp,
      le_div_iff₀ (by positivity)] at hge
    linarith
  · have ha := exp_neg_pi_mul_lt_quarter_of_half_le hz
    have h1 := norm_theta2_le z
    have h2 : 2 * Real.exp (-π * z.im / 4) / (1 - Real.exp (-π * z.im)) ≤
        3 * Real.exp (-π * z.im / 4) := by
      rw [div_le_iff₀ (by linarith)]
      have hpos : 0 < Real.exp (-π * z.im / 4) := Real.exp_pos _
      nlinarith
    exact h1.trans h2

/-- Uniform lower and upper bounds on `‖θ₂(z)⁴‖` for `Im z ≥ 1/2`. -/
theorem norm_theta2_pow_four_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    Real.exp (-π * z.im) ≤ ‖theta2 z ^ 4‖ ∧ ‖theta2 z ^ 4‖ ≤ 81 * Real.exp (-π * z.im) := by
  obtain ⟨hlo, hhi⟩ := norm_theta2_bounds_of_half_le hz
  have hexp4 : Real.exp (-π * z.im / 4) ^ 4 = Real.exp (-π * z.im) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [norm_pow]
  constructor
  · calc Real.exp (-π * z.im) = Real.exp (-π * z.im / 4) ^ 4 := hexp4.symm
      _ ≤ ‖theta2 z‖ ^ 4 := by gcongr
  · calc ‖theta2 z‖ ^ 4 ≤ (3 * Real.exp (-π * z.im / 4)) ^ 4 := by gcongr
      _ = 81 * Real.exp (-π * z.im / 4) ^ 4 := by ring
      _ = 81 * Real.exp (-π * z.im) := by rw [hexp4]

/-- Uniform lower and upper bounds on `‖Δ(z)‖` for `Im z ≥ 1/2`. -/
theorem norm_discriminant_bounds_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im) ≤ ‖ModularForm.discriminant z‖ ∧
      ‖ModularForm.discriminant z‖ ≤ (2 : ℝ) ^ 24 * Real.exp (-2 * π * z.im) := by
  rw [discriminant_eq_theta, norm_div, Complex.norm_ofNat, norm_pow, norm_mul, norm_mul]
  obtain ⟨h2lo, h2hi⟩ := norm_theta2_bounds_of_half_le hz
  obtain ⟨h3lo, h3hi⟩ := norm_theta3_bounds_of_half_le hz
  obtain ⟨h4lo, h4hi⟩ := norm_theta4_bounds_of_half_le hz
  have hexp8 : Real.exp (-π * z.im / 4) ^ 8 = Real.exp (-2 * π * z.im) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  constructor
  · have hpow : (Real.exp (-π * z.im / 4) * (1 / 4) * (1 / 4)) ^ 8 ≤
        (‖theta2 z‖ * ‖theta3 z‖ * ‖theta4 z‖) ^ 8 := by gcongr
    have heq : (Real.exp (-π * z.im / 4) * (1 / 4) * (1 / 4)) ^ 8 / 256 =
        (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * z.im) := by
      rw [mul_pow, mul_pow, hexp8]; norm_num; ring
    rw [← heq]
    exact div_le_div_of_nonneg_right hpow (by norm_num)
  · have hpow : (‖theta2 z‖ * ‖theta3 z‖ * ‖theta4 z‖) ^ 8 ≤
        (3 * Real.exp (-π * z.im / 4) * 2 * 2) ^ 8 := by gcongr
    calc (‖theta2 z‖ * ‖theta3 z‖ * ‖theta4 z‖) ^ 8 / 256
        ≤ (3 * Real.exp (-π * z.im / 4) * 2 * 2) ^ 8 / 256 :=
            div_le_div_of_nonneg_right hpow (by norm_num)
      _ = ((12 : ℝ) ^ 8 / 256) * Real.exp (-2 * π * z.im) := by
            have : (3 * Real.exp (-π * z.im / 4) * 2 * 2) ^ 8 =
                (12 : ℝ) ^ 8 * Real.exp (-π * z.im / 4) ^ 8 := by ring
            rw [this, hexp8]; ring
      _ ≤ (2 : ℝ) ^ 24 * Real.exp (-2 * π * z.im) := by
            gcongr; norm_num

/-- Uniform asymptotic `Δ(z) / exp(2πi z) = 1 + O(exp(-π Im z))` on `{Im z ≥ 1/2}`. -/
theorem norm_discriminant_div_q_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖ModularForm.discriminant z / cexp (2 * π * I * (z : ℂ)) - 1‖ ≤
      (2 : ℝ) ^ 30 * Real.exp (-π * z.im) := by
  set w2 := theta2 z / (2 * cexp (π * I * (z : ℂ) / 4))
  set w3 := theta3 z
  set w4 := theta4 z
  have ha := exp_neg_pi_mul_lt_quarter_of_half_le hz
  have hq := exp_neg_two_pi_mul_lt_of_half_le hz
  have hsq : Real.exp (-2 * π * z.im) = Real.exp (-π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hw2_sub : ‖w2 - 1‖ ≤ 2 * Real.exp (-2 * π * z.im) :=
    norm_theta2_div_two_exp_sub_one_le_of_half_le hz
  have hw2_sub' : ‖w2 - 1‖ ≤ Real.exp (-π * z.im) := by
    have hpos : 0 < Real.exp (-π * z.im) := Real.exp_pos _
    rw [hsq] at hw2_sub; nlinarith
  have hw3_sub : ‖w3 - 1‖ ≤ 3 * Real.exp (-π * z.im) := norm_theta3_sub_one_le_of_half_le hz
  have hw4_sub : ‖w4 - 1‖ ≤ 3 * Real.exp (-π * z.im) := norm_theta4_sub_one_le_of_half_le hz
  have hw2_le : ‖w2‖ ≤ 2 := by
    have h := norm_add_le (w2 - 1) 1
    simp only [sub_add_cancel, norm_one] at h; linarith
  have hw3_le : ‖w3‖ ≤ 2 := (norm_theta3_bounds_of_half_le hz).2
  have hw4_le : ‖w4‖ ≤ 2 := (norm_theta4_bounds_of_half_le hz).2
  have hprod_eq : ModularForm.discriminant z / cexp (2 * π * I * (z : ℂ)) =
      (w2 * w3 * w4) ^ 8 := by
    rw [discriminant_eq_theta]
    have hexp8 : (2 * cexp (π * I * (z : ℂ) / 4)) ^ 8 = 256 * cexp (2 * π * I * (z : ℂ)) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      have harg : (8 : ℕ) * (π * I * (z : ℂ) / 4) = 2 * π * I * (z : ℂ) := by push_cast; ring
      rw [harg]; norm_num
    have hne : cexp (2 * π * I * (z : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    simp only [w2, w3, w4, mul_pow, div_pow, hexp8]
    field_simp
  have h1 : ‖w2 * w3 * w4 - 1‖ ≤ 20 * Real.exp (-π * z.im) := by
    have heq : w2 * w3 * w4 - 1 = (w2 - 1) * (w3 * w4) + (w3 - 1) * w4 + (w4 - 1) := by ring
    rw [heq]
    have htri : ‖(w2 - 1) * (w3 * w4) + (w3 - 1) * w4 + (w4 - 1)‖ ≤
        ‖(w2 - 1) * (w3 * w4)‖ + ‖(w3 - 1) * w4‖ + ‖w4 - 1‖ := by
      linarith [norm_add_le ((w2 - 1) * (w3 * w4) + (w3 - 1) * w4) (w4 - 1),
        norm_add_le ((w2 - 1) * (w3 * w4)) ((w3 - 1) * w4)]
    simp only [norm_mul] at htri
    have hpos : 0 ≤ Real.exp (-π * z.im) := (Real.exp_pos _).le
    have hmul1 : ‖w2 - 1‖ * (‖w3‖ * ‖w4‖) ≤ Real.exp (-π * z.im) * (2 * 2) := by gcongr
    have hmul2 : ‖w3 - 1‖ * ‖w4‖ ≤ (3 * Real.exp (-π * z.im)) * 2 := by gcongr
    linarith
  have hprod_le : ‖w2 * w3 * w4‖ ≤ 8 := by
    rw [norm_mul, norm_mul]
    calc ‖w2‖ * ‖w3‖ * ‖w4‖ ≤ 2 * 2 * 2 := by gcongr
      _ = 8 := by norm_num
  have hpow : ∀ n : ℕ, ‖(w2 * w3 * w4) ^ n - 1‖ ≤ (9 : ℝ) ^ n * (20 * Real.exp (-π * z.im)) := by
    intro n; induction n with
    | zero => simp only [pow_zero, sub_self, norm_zero, one_mul]; positivity
    | succ k ih =>
      have heq : (w2 * w3 * w4) ^ (k + 1) - 1 =
          (w2 * w3 * w4) * ((w2 * w3 * w4) ^ k - 1) + (w2 * w3 * w4 - 1) := by ring
      rw [heq]
      have hpos : 0 ≤ Real.exp (-π * z.im) := (Real.exp_pos _).le
      have hk1 : (1 : ℝ) ≤ (9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc ‖(w2 * w3 * w4) * ((w2 * w3 * w4) ^ k - 1) + (w2 * w3 * w4 - 1)‖
          ≤ ‖w2 * w3 * w4‖ * ‖(w2 * w3 * w4) ^ k - 1‖ + ‖w2 * w3 * w4 - 1‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ 8 * ((9 : ℝ) ^ k * (20 * Real.exp (-π * z.im))) + 20 * Real.exp (-π * z.im) := by
              gcongr
        _ ≤ 8 * ((9 : ℝ) ^ k * (20 * Real.exp (-π * z.im))) +
              (9 : ℝ) ^ k * (20 * Real.exp (-π * z.im)) := by nlinarith
        _ = (9 : ℝ) ^ (k + 1) * (20 * Real.exp (-π * z.im)) := by rw [pow_succ']; ring
  rw [hprod_eq]
  have h8 := hpow 8
  have hnum : (9 : ℝ) ^ 8 * 20 ≤ (2 : ℝ) ^ 30 := by norm_num
  have hpos : 0 ≤ Real.exp (-π * z.im) := (Real.exp_pos _).le
  calc ‖(w2 * w3 * w4) ^ 8 - 1‖ ≤ (9 : ℝ) ^ 8 * (20 * Real.exp (-π * z.im)) := h8
    _ = ((9 : ℝ) ^ 8 * 20) * Real.exp (-π * z.im) := by ring
    _ ≤ (2 : ℝ) ^ 30 * Real.exp (-π * z.im) := by gcongr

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
        cexp (2 * π * I * (z : ℂ)) ^ (n + 2)‖ ≤ 320 * Real.exp (-4 * π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hq_pos : 0 < ‖q‖ := by rw [hqn]; exact Real.exp_pos _
  have hq_lt : ‖q‖ < 1 / 16 := by rw [hqn]; exact exp_neg_two_pi_mul_lt_of_half_le hz
  have h12q : 12 * ‖q‖ < 3 / 4 := by linarith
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
        ≤ (64 * (12 : ℝ) ^ n) * ‖q‖ ^ (n + 2) := by gcongr; exact hsig.trans h6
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
    _ ≤ 320 * ‖q‖ ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg ‖q‖]
    _ = 320 * Real.exp (-4 * π * z.im) := by rw [hsq]

private lemma summable_sigma_mul_cexp_pow {k : ℕ} (hk : 2 ≤ k) (z : ℍ) :
    Summable fun n : ℕ => (ArithmeticFunction.sigma (k - 1) n : ℂ) *
      cexp (2 * π * I * (z : ℂ)) ^ n := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have hq_lt : ‖q‖ < 1 := by
    rw [hqn, Real.exp_lt_one_iff]
    have : 0 < 2 * π * z.im := by positivity [Real.pi_pos, z.im_pos]
    linarith
  have hpow : Summable fun n : ℕ => (n : ℝ) ^ k * ‖q‖ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_of_nonneg (norm_nonneg q)])
  refine Summable.of_norm_bounded hpow fun n => ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hsig : (ArithmeticFunction.sigma (k - 1) n : ℝ) ≤ (n : ℝ) ^ k := by
    have h1 := ArithmeticFunction.sigma_le_pow_succ (k - 1) n
    have h2 : k - 1 + 1 = k := by omega
    rw [h2] at h1
    exact_mod_cast h1
  gcongr

/-- Uniform `E₂(z) - 1` estimate on `{Im z ≥ 1/2}`. -/
theorem norm_E2_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E2 z - 1‖ ≤ 600 * Real.exp (-2 * π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have htail : E2 z - (1 - 24 * q) =
      -24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 2) : ℂ) * q ^ (n + 2) := by
    rw [E2_eq_tsum_cexp]
    have hS : Summable fun n : ℕ =>
        (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * q ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 2) (by norm_num) z)
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 1 n : ℂ) * q ^ n),
      hS.tsum_eq_zero_add]
    have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
    simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]; ring
  have ht2 : ‖E2 z - (1 - 24 * q)‖ ≤ 24 * 320 * Real.exp (-4 * π * z.im) := by
    rw [htail, norm_mul, norm_neg, Complex.norm_ofNat]
    linarith [norm_tsum_sigma_tail_le (k := 1) (by norm_num) hz]
  have hq_lt : Real.exp (-2 * π * z.im) < 1 / 16 := exp_neg_two_pi_mul_lt_of_half_le hz
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hsq : Real.exp (-4 * π * z.im) = Real.exp (-2 * π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h := norm_add_le (E2 z - (1 - 24 * q)) (-24 * q)
  have heq : E2 z - 1 = (E2 z - (1 - 24 * q)) + (-24 * q) := by ring
  rw [heq]; rw [norm_mul, norm_neg, Complex.norm_ofNat, hqn] at h
  rw [hsq] at ht2; nlinarith

/-- Uniform `E₄(z) - 1` estimate on `{Im z ≥ 1/2}`. -/
theorem norm_E₄_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E₄ z - 1‖ ≤ 6000 * Real.exp (-2 * π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have htail : E₄ z - (1 + 240 * q) =
      240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 2) : ℂ) * q ^ (n + 2) := by
    have h := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ z
    have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
    have hcoeff : (2 * ((4 : ℕ) : ℂ) / (bernoulli 4 : ℂ)) = -240 := by
      rw [hb4]; push_cast; norm_num
    change E (by norm_num : 3 ≤ 4) z - _ = _
    rw [h, hcoeff]; simp_rw [zpow_natCast]
    have hS : Summable fun n : ℕ => (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * q ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 4) (by norm_num) z)
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 3 n : ℂ) * q ^ n),
      hS.tsum_eq_zero_add]
    have hs1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
    simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]; ring
  have ht4 : ‖E₄ z - (1 + 240 * q)‖ ≤ 240 * 320 * Real.exp (-4 * π * z.im) := by
    rw [htail, norm_mul, Complex.norm_ofNat]
    linarith [norm_tsum_sigma_tail_le (k := 3) (by norm_num) hz]
  have hq_lt : Real.exp (-2 * π * z.im) < 1 / 16 := exp_neg_two_pi_mul_lt_of_half_le hz
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hsq : Real.exp (-4 * π * z.im) = Real.exp (-2 * π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h := norm_add_le (E₄ z - (1 + 240 * q)) (240 * q)
  have heq : E₄ z - 1 = (E₄ z - (1 + 240 * q)) + 240 * q := by ring
  rw [heq]; rw [norm_mul, Complex.norm_ofNat, hqn] at h
  rw [hsq] at ht4; nlinarith

/-- Uniform `E₆(z) - 1` estimate on `{Im z ≥ 1/2}`. -/
theorem norm_E₆_sub_one_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E₆ z - 1‖ ≤ 12000 * Real.exp (-2 * π * z.im) := by
  set q := cexp (2 * π * I * (z : ℂ))
  have hqn : ‖q‖ = Real.exp (-2 * π * z.im) := by
    simp only [q, Complex.norm_exp]; congr 1
    have : (2 * π * I * (z : ℂ)) = ((2 * π : ℝ) : ℂ) * (I * (z : ℂ)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]; ring
  have htail : E₆ z - (1 - 504 * q) =
      -504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 2) : ℂ) * q ^ (n + 2) := by
    have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ z
    have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
    have hcoeff : (2 * ((6 : ℕ) : ℂ) / (bernoulli 6 : ℂ)) = 504 := by
      rw [hb6]; push_cast; norm_num
    change E (by norm_num : 3 ≤ 6) z - _ = _
    rw [h, hcoeff]; simp_rw [zpow_natCast]
    have hS : Summable fun n : ℕ => (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * q ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr (summable_sigma_mul_cexp_pow (k := 6) (by norm_num) z)
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 5 n : ℂ) * q ^ n),
      hS.tsum_eq_zero_add]
    have hs1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
    simp only [zero_add, hs1, Nat.cast_one, one_mul, pow_one]; ring
  have ht6 : ‖E₆ z - (1 - 504 * q)‖ ≤ 504 * 320 * Real.exp (-4 * π * z.im) := by
    rw [htail, norm_mul, norm_neg, Complex.norm_ofNat]
    linarith [norm_tsum_sigma_tail_le (k := 5) (by norm_num) hz]
  have hq_lt : Real.exp (-2 * π * z.im) < 1 / 16 := exp_neg_two_pi_mul_lt_of_half_le hz
  have hq_pos : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  have hsq : Real.exp (-4 * π * z.im) = Real.exp (-2 * π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h := norm_add_le (E₆ z - (1 - 504 * q)) (-504 * q)
  have heq : E₆ z - 1 = (E₆ z - (1 - 504 * q)) + (-504 * q) := by ring
  rw [heq]; rw [norm_mul, norm_neg, Complex.norm_ofNat, hqn] at h
  rw [hsq] at ht6; nlinarith

/-- Uniform upper bounds on `E₂`, `E₄`, `E₆` on `{Im z ≥ 1/2}`. -/
theorem norm_E2_E₄_E₆_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E2 z‖ ≤ 40 ∧ ‖E₄ z‖ ≤ 400 ∧ ‖E₆ z‖ ≤ 800 := by
  have hq := exp_neg_two_pi_mul_lt_of_half_le hz
  have h2 := norm_E2_sub_one_le_of_half_le hz
  have h4 := norm_E₄_sub_one_le_of_half_le hz
  have h6 := norm_E₆_sub_one_le_of_half_le hz
  have ht2 := norm_add_le (E2 z - 1) 1
  have ht4 := norm_add_le (E₄ z - 1) 1
  have ht6 := norm_add_le (E₆ z - 1) 1
  simp only [sub_add_cancel, norm_one] at ht2 ht4 ht6
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Uniform `O(q)` estimates for `E₂² - E₄`, `E₂ E₆ - E₄²`, and `E₆ - E₂ E₄` on `{Im z ≥ 1/2}`. -/
theorem norm_eisenstein_cusp_combos_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖E2 z ^ 2 - E₄ z‖ ≤ 40000 * Real.exp (-2 * π * z.im) ∧
    ‖E2 z * E₆ z - E₄ z ^ 2‖ ≤ 6000000 * Real.exp (-2 * π * z.im) ∧
    ‖E₆ z - E2 z * E₄ z‖ ≤ 300000 * Real.exp (-2 * π * z.im) := by
  have h2 := norm_E2_sub_one_le_of_half_le hz
  have h4 := norm_E₄_sub_one_le_of_half_le hz
  have h6 := norm_E₆_sub_one_le_of_half_le hz
  obtain ⟨b2, b4, b6⟩ := norm_E2_E₄_E₆_le_of_half_le hz
  have hpos : 0 ≤ Real.exp (-2 * π * z.im) := (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · have heq : E2 z ^ 2 - E₄ z = (E2 z - 1) * (E2 z + 1) - (E₄ z - 1) := by ring
    rw [heq]
    have htri := norm_sub_le ((E2 z - 1) * (E2 z + 1)) (E₄ z - 1)
    rw [norm_mul] at htri
    have hadd : ‖E2 z + 1‖ ≤ 41 := by
      have := norm_add_le (E2 z) 1; rw [norm_one] at this; linarith
    have hm : ‖E2 z - 1‖ * ‖E2 z + 1‖ ≤ (600 * Real.exp (-2 * π * z.im)) * 41 := by gcongr
    linarith
  · have heq : E2 z * E₆ z - E₄ z ^ 2 =
        (E2 z - 1) * E₆ z + (E₆ z - 1) - (E₄ z - 1) * (E₄ z + 1) := by ring
    rw [heq]
    have h1 := norm_sub_le ((E2 z - 1) * E₆ z + (E₆ z - 1)) ((E₄ z - 1) * (E₄ z + 1))
    have h2' := norm_add_le ((E2 z - 1) * E₆ z) (E₆ z - 1)
    rw [norm_mul] at h1
    rw [norm_mul] at h2'
    have hadd4 : ‖E₄ z + 1‖ ≤ 401 := by
      have := norm_add_le (E₄ z) 1; rw [norm_one] at this; linarith
    have hm1 : ‖E2 z - 1‖ * ‖E₆ z‖ ≤ (600 * Real.exp (-2 * π * z.im)) * 800 := by gcongr
    have hm2 : ‖E₄ z - 1‖ * ‖E₄ z + 1‖ ≤ (6000 * Real.exp (-2 * π * z.im)) * 401 := by gcongr
    linarith
  · have heq : E₆ z - E2 z * E₄ z = (E₆ z - 1) - (E2 z - 1) * E₄ z - (E₄ z - 1) := by ring
    rw [heq]
    have h1 := norm_sub_le ((E₆ z - 1) - (E2 z - 1) * E₄ z) (E₄ z - 1)
    have h2' := norm_sub_le (E₆ z - 1) ((E2 z - 1) * E₄ z)
    rw [norm_mul] at h2'
    have hm : ‖E2 z - 1‖ * ‖E₄ z‖ ≤ (600 * Real.exp (-2 * π * z.im)) * 400 := by gcongr
    linarith

/-! ### Section 2: `jInv`, `lambda`, `K2`, modular identities, and derivatives -/

/-- The modular `j`-invariant `j(z) = E₄(z)³ / Δ(z)`. -/
def jInv (z : ℍ) : ℂ := E₄ z ^ 3 / ModularForm.discriminant z

/-- The modular lambda function `λ(z) = θ₂(z)⁴ / θ₃(z)⁴`. -/
def lambda (z : ℍ) : ℂ := theta2 z ^ 4 / theta3 z ^ 4

/-- The level-2 modular Hauptmodul `K₂(z) = 256 θ₃(z)⁴ θ₄(z)⁴ / θ₂(z)⁸`. -/
def K2 (z : ℍ) : ℂ := 256 * theta3 z ^ 4 * theta4 z ^ 4 / theta2 z ^ 8

/-- `j(z) - 1728 = E₆(z)² / Δ(z)`. -/
theorem jInv_sub_1728 (z : ℍ) :
    jInv z - 1728 = E₆ z ^ 2 / ModularForm.discriminant z := by
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  have hne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  unfold jInv
  field_simp
  linear_combination -1728 * hΔ

/-- Full `SL(2, ℤ)`-invariance of `jInv`. -/
theorem jInv_smul (γ : SL(2, ℤ)) (z : ℍ) : jInv (γ • z) = jInv z := by
  unfold jInv
  rw [E₄_smul, discriminant_smul, mul_pow]
  have hd : denom γ z ≠ 0 := denom_ne_zero γ z
  have hΔ : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  field_simp

theorem jInv_vadd_one (z : ℍ) : jInv ((1 : ℝ) +ᵥ z) = jInv z := by
  rw [← UpperHalfPlane.modular_T_smul]
  exact jInv_smul ModularGroup.T z

theorem jInv_S_smul (z : ℍ) : jInv (ModularGroup.S • z) = jInv z :=
  jInv_smul ModularGroup.S z

theorem jInv_negConj (z : ℍ) : jInv (negConj z) = starRingEnd ℂ (jInv z) := by
  unfold jInv
  rw [E₄_negConj, discriminant_negConj, map_div₀, map_pow]

theorem lambda_ne_zero (z : ℍ) : lambda z ≠ 0 :=
  div_ne_zero (pow_ne_zero 4 (theta2_ne_zero z)) (pow_ne_zero 4 (theta3_ne_zero z))

theorem one_sub_lambda_eq (z : ℍ) : 1 - lambda z = theta4 z ^ 4 / theta3 z ^ 4 := by
  unfold lambda
  have h3 : theta3 z ^ 4 ≠ 0 := pow_ne_zero 4 (theta3_ne_zero z)
  rw [sub_eq_iff_eq_add, ← add_div, add_comm, ← jacobi_abstruse_identity z, div_self h3]

theorem one_sub_lambda_ne_zero (z : ℍ) : 1 - lambda z ≠ 0 := by
  rw [one_sub_lambda_eq]
  exact div_ne_zero (pow_ne_zero 4 (theta4_ne_zero z)) (pow_ne_zero 4 (theta3_ne_zero z))

theorem lambda_S_smul (z : ℍ) : lambda (ModularGroup.S • z) = 1 - lambda z := by
  rw [one_sub_lambda_eq]
  unfold lambda
  rw [theta2_S_smul_pow_four, theta3_S_smul_pow_four]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h3 : theta3 z ^ 4 ≠ 0 := pow_ne_zero 4 (theta3_ne_zero z)
  field_simp

theorem lambda_vadd_one (z : ℍ) : lambda ((1 : ℝ) +ᵥ z) = -lambda z / (1 - lambda z) := by
  rw [one_sub_lambda_eq]
  unfold lambda
  rw [theta2_pow_four_vadd_one, theta3_vadd_one]
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  field_simp

theorem lambda_negConj (z : ℍ) : lambda (negConj z) = starRingEnd ℂ (lambda z) := by
  unfold lambda
  rw [theta2_negConj, theta3_negConj, map_div₀, map_pow, map_pow]

theorem K2_ne_zero (z : ℍ) : K2 z ≠ 0 := by
  unfold K2
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 (theta3_ne_zero z)))
      (pow_ne_zero 4 (theta4_ne_zero z)))
    (pow_ne_zero 8 (theta2_ne_zero z))

/-- `K₂(z) = 256 (1 - λ(z)) / λ(z)²`. -/
theorem K2_eq_lambda (z : ℍ) : K2 z = 256 * (1 - lambda z) / lambda z ^ 2 := by
  rw [one_sub_lambda_eq]
  unfold K2 lambda
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  field_simp

/-- `j(z) = (K₂(z) + 256)³ / K₂(z)²`. -/
theorem jInv_eq_K2 (z : ℍ) : jInv z = (K2 z + 256) ^ 3 / K2 z ^ 2 := by
  unfold jInv K2
  rw [E₄_eq_theta, discriminant_eq_theta]
  have hj := jacobi_abstruse_identity z
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  have h28 : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have h38 : theta3 z ^ 8 = (theta3 z ^ 4) ^ 2 := by ring
  have h48 : theta4 z ^ 8 = (theta4 z ^ 4) ^ 2 := by ring
  have hprod : (theta2 z * theta3 z * theta4 z) ^ 8 =
      (theta2 z ^ 4) ^ 2 * (theta3 z ^ 4) ^ 2 * (theta4 z ^ 4) ^ 2 := by ring
  rw [h28, h38, h48, hprod, hj]
  have h24 : theta2 z ^ 4 ≠ 0 := pow_ne_zero 4 h2
  have h44 : theta4 z ^ 4 ≠ 0 := pow_ne_zero 4 h4
  have h34 : theta2 z ^ 4 + theta4 z ^ 4 ≠ 0 := by rw [← hj]; exact pow_ne_zero 4 h3
  field_simp
  ring

/-- `j(z) = 256 (1 - λ(z) + λ(z)²)³ / (λ(z)² (1 - λ(z))²)`. -/
theorem jInv_eq_lambda (z : ℍ) :
    jInv z = 256 * (1 - lambda z + lambda z ^ 2) ^ 3 / (lambda z ^ 2 * (1 - lambda z) ^ 2) := by
  rw [jInv_eq_K2, K2_eq_lambda]
  have hl : lambda z ≠ 0 := lambda_ne_zero z
  have hl1 : 1 - lambda z ≠ 0 := one_sub_lambda_ne_zero z
  field_simp

theorem K2_vadd_one (z : ℍ) : K2 ((1 : ℝ) +ᵥ z) = K2 z := by
  unfold K2
  have h2 : theta2 ((1 : ℝ) +ᵥ z) ^ 8 = theta2 z ^ 8 := by
    calc theta2 ((1 : ℝ) +ᵥ z) ^ 8 = (theta2 ((1 : ℝ) +ᵥ z) ^ 4) ^ 2 := by ring
      _ = (-(theta2 z ^ 4)) ^ 2 := by rw [theta2_pow_four_vadd_one]
      _ = theta2 z ^ 8 := by ring
  rw [theta3_vadd_one, theta4_vadd_one, h2]
  ring

theorem K2_S_smul (z : ℍ) :
    K2 (ModularGroup.S • z) = 256 * theta3 z ^ 4 * theta2 z ^ 4 / theta4 z ^ 8 := by
  unfold K2
  have h28 : theta2 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * theta4 z ^ 8 := by
    calc theta2 (ModularGroup.S • z) ^ 8 = (theta2 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
      _ = (-(z : ℂ) ^ 2 * theta4 z ^ 4) ^ 2 := by rw [theta2_S_smul_pow_four]
      _ = (z : ℂ) ^ 4 * theta4 z ^ 8 := by ring
  rw [theta3_S_smul_pow_four, theta4_S_smul_pow_four, h28]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h4 : theta4 z ≠ 0 := theta4_ne_zero z
  field_simp

theorem K2_S_smul_vadd_one (z : ℍ) :
    K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) =
      -256 * theta4 z ^ 4 * theta2 z ^ 4 / theta3 z ^ 8 := by
  rw [K2_S_smul, theta3_vadd_one, theta2_pow_four_vadd_one]
  have h48 : theta4 ((1 : ℝ) +ᵥ z) ^ 8 = theta3 z ^ 8 := by
    calc theta4 ((1 : ℝ) +ᵥ z) ^ 8 = (theta4 ((1 : ℝ) +ᵥ z) ^ 4) ^ 2 := by ring
      _ = (theta3 z ^ 4) ^ 2 := by rw [theta4_vadd_one]
      _ = theta3 z ^ 8 := by ring
  rw [h48]; ring

theorem K2_negConj (z : ℍ) : K2 (negConj z) = starRingEnd ℂ (K2 z) := by
  unfold K2
  rw [theta3_negConj, theta4_negConj, theta2_negConj]
  simp [map_div₀, map_mul, map_pow, map_ofNat]

theorem differentiableOn_jInv : DifferentiableOn ℂ (jInv ∘ ofComplex) upperHalfPlaneSet := by
  intro w hw
  exact ((differentiableOn_E₄ w hw).pow 3).div (differentiableOn_discriminant w hw)
    (ModularForm.discriminant_ne_zero _)

theorem differentiableOn_lambda : DifferentiableOn ℂ (lambda ∘ ofComplex) upperHalfPlaneSet := by
  intro w hw
  exact ((differentiableOn_theta2 w hw).pow 4).div ((differentiableOn_theta3 w hw).pow 4)
    (pow_ne_zero 4 (theta3_ne_zero _))

theorem differentiableOn_K2 : DifferentiableOn ℂ (K2 ∘ ofComplex) upperHalfPlaneSet := by
  intro w hw
  exact ((((differentiableOn_theta3 w hw).pow 4).const_mul 256).mul
    ((differentiableOn_theta4 w hw).pow 4)).div ((differentiableOn_theta2 w hw).pow 8)
    (pow_ne_zero 8 (theta2_ne_zero _))

/-- Derivative of `jInv`: `j'(z) = 2πi (-E₄(z)² E₆(z) / Δ(z))`. -/
theorem hasDerivAt_jInv (z : ℍ) :
    HasDerivAt (jInv ∘ ofComplex)
      (2 * π * I * (-E₄ z ^ 2 * E₆ z / ModularForm.discriminant z)) (z : ℂ) := by
  have h4 := (hasDerivAt_E₄ z).pow 3
  have hΔ := hasDerivAt_discriminant z
  have hne : ModularForm.discriminant z ≠ 0 := ModularForm.discriminant_ne_zero z
  have hdiv : HasDerivAt (jInv ∘ ofComplex) _ (z : ℂ) :=
    h4.div hΔ (by simpa using hne)
  refine hdiv.congr_deriv ?_
  simp only [Pi.pow_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply]
  field_simp
  ring

private lemma exp_neg_twelve_lt : Real.exp (-12 : ℝ) < 1 / 16000 := by
  have hhalf_e : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
    have := Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num); linarith
  have hp24 : (3 / 2 : ℝ) ^ 24 < Real.exp (1 / 2) ^ 24 :=
    pow_lt_pow_left₀ hhalf_e (by norm_num) (by norm_num)
  have h24e : Real.exp (1 / 2) ^ 24 = Real.exp 12 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hnum : (16000 : ℝ) < (3 / 2 : ℝ) ^ 24 := by norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- Derivative of `lambda`: `λ'(z) = πi λ(z) θ₄(z)⁴`. -/
theorem hasDerivAt_lambda (z : ℍ) :
    HasDerivAt (lambda ∘ ofComplex) (π * I * (lambda z * theta4 z ^ 4)) (z : ℂ) := by
  let f : ℂ → ℂ := fun w =>
    deriv (lambda ∘ ofComplex) w - π * I * (lambda (ofComplex w) * theta4 (ofComplex w) ^ 4)
  have hf_diff : DifferentiableOn ℂ f upperHalfPlaneSet := by
    have hd : DifferentiableOn ℂ (deriv (lambda ∘ ofComplex)) upperHalfPlaneSet :=
      differentiableOn_lambda.deriv isOpen_upperHalfPlaneSet
    exact hd.sub (((differentiableOn_lambda.mul
      (differentiableOn_theta4.pow 4)).const_mul (π * I)))
  have hchain : ∀ w : ℍ,
      -E₄ w ^ 2 * E₆ w / ModularForm.discriminant w =
        (deriv (lambda ∘ ofComplex) (w : ℂ) / (2 * π * I)) *
          (-256 * (1 - lambda w + lambda w ^ 2) ^ 2 * (2 - lambda w) * (1 + lambda w) *
            (1 - 2 * lambda w) / (lambda w ^ 3 * (1 - lambda w) ^ 3)) := by
    intro w
    let R : ℂ → ℂ := fun l => 256 * (1 - l + l ^ 2) ^ 3 / (l ^ 2 * (1 - l) ^ 2)
    have hR : HasDerivAt R
        (-256 * (1 - lambda w + lambda w ^ 2) ^ 2 * (2 - lambda w) * (1 + lambda w) *
          (1 - 2 * lambda w) / (lambda w ^ 3 * (1 - lambda w) ^ 3)) (lambda w) := by
      have hl : lambda w ≠ 0 := lambda_ne_zero w
      have hl1 : 1 - lambda w ≠ 0 := one_sub_lambda_ne_zero w
      have h1 : HasDerivAt (fun l : ℂ => 1 - l + l ^ 2) (-1 + 2 * lambda w) (lambda w) := by
        have ha : HasDerivAt (fun l : ℂ => 1 - l + l ^ 2) _ (lambda w) :=
          ((hasDerivAt_const (lambda w) (1 : ℂ)).sub (hasDerivAt_id (lambda w))).add
            ((hasDerivAt_id (lambda w)).pow 2)
        refine ha.congr_deriv ?_; simp
      have hnum : HasDerivAt (fun l : ℂ => 256 * (1 - l + l ^ 2) ^ 3)
          (256 * (3 * (1 - lambda w + lambda w ^ 2) ^ 2 * (-1 + 2 * lambda w))) (lambda w) := by
        have h2 : HasDerivAt (fun l : ℂ => 256 * (1 - l + l ^ 2) ^ 3) _ (lambda w) :=
          (h1.pow 3).const_mul (256 : ℂ)
        refine h2.congr_deriv ?_; simp
      have hden : HasDerivAt (fun l : ℂ => l ^ 2 * (1 - l) ^ 2)
          (2 * lambda w * (1 - lambda w) ^ 2 + lambda w ^ 2 * (2 * (1 - lambda w) * (-1)))
          (lambda w) := by
        have h1' : HasDerivAt (fun l : ℂ => l ^ 2) (2 * lambda w) (lambda w) := by
          have := (hasDerivAt_id (lambda w)).pow 2
          exact this.congr_deriv (by simp)
        have h2' :
            HasDerivAt (fun l : ℂ => (1 - l) ^ 2) (2 * (1 - lambda w) * (-1)) (lambda w) := by
          have := ((hasDerivAt_const (lambda w) (1 : ℂ)).sub (hasDerivAt_id (lambda w))).pow 2
          exact this.congr_deriv (by simp)
        exact h1'.mul h2'
      have hd : HasDerivAt R _ (lambda w) :=
        hnum.div hden (mul_ne_zero (pow_ne_zero 2 hl) (pow_ne_zero 2 hl1))
      refine hd.congr_deriv ?_
      field_simp; ring
    have hlam_d : HasDerivAt (lambda ∘ ofComplex) (deriv (lambda ∘ ofComplex) (w : ℂ)) (w : ℂ) :=
      (differentiableOn_lambda.differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds w.im_pos)).hasDerivAt
    have hR' : HasDerivAt R
        (-256 * (1 - lambda w + lambda w ^ 2) ^ 2 * (2 - lambda w) * (1 + lambda w) *
          (1 - 2 * lambda w) / (lambda w ^ 3 * (1 - lambda w) ^ 3))
        ((lambda ∘ ofComplex) (w : ℂ)) := by
      simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hR
    have hcomp := hR'.comp (w : ℂ) hlam_d
    have hEq : (R ∘ (lambda ∘ ofComplex)) =ᶠ[𝓝 (w : ℂ)] (jInv ∘ ofComplex) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds w.im_pos] with u hu
      simp only [Function.comp_apply, R, ← jInv_eq_lambda]
    have hj1 := hcomp.congr_of_eventuallyEq hEq.symm
    have huniq := hj1.unique (hasDerivAt_jInv w)
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2pi] at huniq ⊢
    linear_combination -huniq
  have hfactor : ∀ w : ℍ,
      -E₄ w ^ 2 * E₆ w / ModularForm.discriminant w =
        ((1 / 2 : ℂ) * lambda w * theta4 w ^ 4) *
          (-256 * (1 - lambda w + lambda w ^ 2) ^ 2 * (2 - lambda w) * (1 + lambda w) *
            (1 - 2 * lambda w) / (lambda w ^ 3 * (1 - lambda w) ^ 3)) := by
    intro w
    rw [E₄_eq_theta, E₆_eq_theta, discriminant_eq_theta]
    unfold lambda
    have hj := jacobi_abstruse_identity w
    have h2 : theta2 w ≠ 0 := theta2_ne_zero w
    have h3 : theta3 w ≠ 0 := theta3_ne_zero w
    have h4 : theta4 w ≠ 0 := theta4_ne_zero w
    have h34 : theta3 w ^ 4 ≠ 0 := pow_ne_zero 4 h3
    have h1l : 1 - theta2 w ^ 4 / theta3 w ^ 4 = theta4 w ^ 4 / theta3 w ^ 4 := by
      rw [sub_eq_iff_eq_add, ← add_div, add_comm, ← hj, div_self h34]
    rw [h1l]
    have h28 : theta2 w ^ 8 = (theta2 w ^ 4) ^ 2 := by ring
    have h38 : theta3 w ^ 8 = (theta3 w ^ 4) ^ 2 := by ring
    have h48 : theta4 w ^ 8 = (theta4 w ^ 4) ^ 2 := by ring
    have hprod : (theta2 w * theta3 w * theta4 w) ^ 8 =
        (theta2 w ^ 4) ^ 2 * (theta3 w ^ 4) ^ 2 * (theta4 w ^ 4) ^ 2 := by ring
    rw [h28, h38, h48, hprod, hj]
    have h24 : theta2 w ^ 4 ≠ 0 := pow_ne_zero 4 h2
    have h44 : theta4 w ^ 4 ≠ 0 := pow_ne_zero 4 h4
    have hsum : theta2 w ^ 4 + theta4 w ^ 4 ≠ 0 := by rw [← hj]; exact h34
    field_simp; ring
  have hf_zero_high : ∀ w : ℂ, 2 < w.im → f w = 0 := by
    intro w hw
    have hw0 : w ∈ upperHalfPlaneSet := by change 0 < w.im; linarith
    set u : ℍ := ofComplex w
    have hu_coe : (u : ℂ) = w := by
      change (ofComplex w : ℂ) = w; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw0]
    have hu_im : 2 ≤ u.im := by rw [← UpperHalfPlane.coe_im, hu_coe]; linarith
    have hhalf : 1 / 2 ≤ u.im := by linarith
    have hexp : Real.exp (-2 * π * u.im) < 1 / 16000 := by
      have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
      exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith)) exp_neg_twelve_lt
    have hE4_ne : E₄ u ≠ 0 := by
      have h4 := norm_E₄_sub_one_le_of_half_le hhalf
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h4; linarith
    have hE6_ne : E₆ u ≠ 0 := by
      have h6 := norm_E₆_sub_one_le_of_half_le hhalf
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h6; linarith
    have hfac_ne :
        -256 * (1 - lambda u + lambda u ^ 2) ^ 2 * (2 - lambda u) * (1 + lambda u) *
          (1 - 2 * lambda u) / (lambda u ^ 3 * (1 - lambda u) ^ 3) ≠ 0 := by
      intro h0
      have h := hfactor u; rw [h0, mul_zero] at h
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hE4_ne)) hE6_ne)
        (ModularForm.discriminant_ne_zero u) h
    have hdiv_eq := mul_right_cancel₀ hfac_ne ((hchain u).symm.trans (hfactor u))
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hderiv : deriv (lambda ∘ ofComplex) (u : ℂ) = π * I * (lambda u * theta4 u ^ 4) := by
      field_simp [h2pi] at hdiv_eq ⊢; linear_combination hdiv_eq
    simp only [f, ← hu_coe, hderiv, UpperHalfPlane.ofComplex_apply, sub_self]
  have hf_zero : ∀ w ∈ upperHalfPlaneSet, f w = 0 := by
    have hconn : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
    have hanal : AnalyticOnNhd ℂ f upperHalfPlaneSet :=
      hf_diff.analyticOnNhd isOpen_upperHalfPlaneSet
    have hpt : (3 * I : ℂ) ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    have hev : f =ᶠ[𝓝 (3 * I : ℂ)] 0 := by
      have hopen : IsOpen {w : ℂ | 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hopen.mem_nhds (by simp; norm_num : (2 : ℝ) < (3 * I : ℂ).im)] with w hw
      exact hf_zero_high w hw
    exact fun w hw => hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hpt hev hw
  have hfz := hf_zero (z : ℂ) z.im_pos
  simp only [f, UpperHalfPlane.ofComplex_apply, sub_eq_zero] at hfz
  rw [← hfz]
  exact (differentiableOn_lambda.differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).hasDerivAt

/-- Derivative of `K₂`: `K₂'(z) = 2πi (-ψ₀(z) θ₃(z)⁴ θ₄(z)⁴)`. -/
theorem hasDerivAt_K2 (z : ℍ) :
    HasDerivAt (K2 ∘ ofComplex)
      (2 * π * I * (-psi0 z * theta3 z ^ 4 * theta4 z ^ 4)) (z : ℂ) := by
  let R : ℂ → ℂ := fun l => 256 * (1 - l) / l ^ 2
  have hl : lambda z ≠ 0 := lambda_ne_zero z
  have hR : HasDerivAt R (256 * (lambda z - 2) / lambda z ^ 3) (lambda z) := by
    have h1 : HasDerivAt (fun l : ℂ => 256 * (1 - l)) (-256) (lambda z) := by
      have ha : HasDerivAt (fun l : ℂ => 256 * (1 - l)) _ (lambda z) :=
        ((hasDerivAt_const (lambda z) (1 : ℂ)).sub (hasDerivAt_id (lambda z))).const_mul 256
      exact ha.congr_deriv (by ring)
    have h2 : HasDerivAt (fun l : ℂ => l ^ 2) (2 * lambda z) (lambda z) := by
      have := (hasDerivAt_id (lambda z)).pow 2
      exact this.congr_deriv (by simp)
    have hd : HasDerivAt R _ (lambda z) := h1.div h2 (pow_ne_zero 2 hl)
    refine hd.congr_deriv ?_
    field_simp; ring
  have hR' : HasDerivAt R (256 * (lambda z - 2) / lambda z ^ 3) ((lambda ∘ ofComplex) (z : ℂ)) := by
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hR
  have hcomp := hR'.comp (z : ℂ) (hasDerivAt_lambda z)
  have hEq : (R ∘ (lambda ∘ ofComplex)) =ᶠ[𝓝 (z : ℂ)] (K2 ∘ ofComplex) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, R, ← K2_eq_lambda]
  have hd := hcomp.congr_of_eventuallyEq hEq.symm
  refine hd.congr_deriv ?_
  unfold psi0 lambda
  have h2 : theta2 z ≠ 0 := theta2_ne_zero z
  have h3 : theta3 z ≠ 0 := theta3_ne_zero z
  have h28 : theta2 z ^ 8 = (theta2 z ^ 4) ^ 2 := by ring
  have hj := jacobi_abstruse_identity z
  rw [h28]
  field_simp
  rw [hj]
  ring

/-- `‖j(z)‖ → ∞` as `Im z → ∞`. -/
theorem tendsto_norm_jInv_atImInfty : Tendsto (fun z : ℍ => ‖jInv z‖) atImInfty atTop := by
  have h1 : Tendsto (fun z : ℍ => Real.exp (2 * π * z.im)) atImInfty atTop := by
    rw [UpperHalfPlane.atImInfty]
    exact (Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π) tendsto_id)).comp
      tendsto_comap
  refine tendsto_atTop_mono' atImInfty ?_
    (h1.const_mul_atTop (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ 27))
  change ∀ᶠ z : ℍ in atImInfty, (1 / (2 : ℝ) ^ 27) * Real.exp (2 * π * z.im) ≤ ‖jInv z‖
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap]
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy z hz
  rw [← hz] at hy
  have hhalf : 1 / 2 ≤ z.im := by linarith
  have hΔ := (norm_discriminant_bounds_of_half_le hhalf).2
  have h4 := norm_E₄_sub_one_le_of_half_le hhalf
  have hq : Real.exp (-2 * π * z.im) < 1 / 16000 := by
    have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith)) exp_neg_twelve_lt
  have h4lo : 1 / 2 ≤ ‖E₄ z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (E₄ z)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hΔpos : 0 < ‖ModularForm.discriminant z‖ :=
    norm_pos_iff.mpr (ModularForm.discriminant_ne_zero z)
  have hexp_inv : (Real.exp (-2 * π * z.im))⁻¹ = Real.exp (2 * π * z.im) := by
    rw [show -2 * π * z.im = -(2 * π * z.im) by ring, Real.exp_neg, inv_inv]
  unfold jInv
  rw [norm_div, norm_pow]
  calc (1 / (2 : ℝ) ^ 27) * Real.exp (2 * π * z.im)
      = (1 / 2 : ℝ) ^ 3 / ((2 : ℝ) ^ 24 * Real.exp (-2 * π * z.im)) := by
          rw [div_eq_mul_inv ((1 / 2 : ℝ) ^ 3), mul_inv, hexp_inv]; ring
    _ ≤ ‖E₄ z‖ ^ 3 / ‖ModularForm.discriminant z‖ := by gcongr

/-! ### Section 3: The holomorphic logarithms `L` and `L_S` of `λ` and `1 - λ` -/

private lemma hasDerivAt_rect_antideriv {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h upperHalfPlaneSet) :
    ∀ w₀ ∈ upperHalfPlaneSet,
      HasDerivAt (fun w : ℂ =>
        (∫ x : ℝ in (0 : ℝ)..w.re, h (x + I)) +
          I * (∫ y : ℝ in (1 : ℝ)..w.im, h (w.re + y * I))) (h w₀) w₀ := by
  let H : ℂ → ℂ := fun w =>
    (∫ x : ℝ in (0 : ℝ)..w.re, h (x + I)) +
      I * (∫ y : ℝ in (1 : ℝ)..w.im, h (w.re + y * I))
  intro w₀ hw₀
  have hrect : ∀ w ∈ upperHalfPlaneSet,
      H w - H w₀ =
        (∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
          I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I)) := by
    intro w hw
    have hbox : Set.uIcc w₀.re w.re ×ℂ Set.uIcc (1 : ℝ) w₀.im ⊆ upperHalfPlaneSet := by
      intro z hz
      exact lt_of_lt_of_le (lt_min zero_lt_one hw₀) hz.2.1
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
    have hcont_line : ∀ (a b y : ℝ), 0 < y →
        IntervalIntegrable (fun x : ℝ => h (x + y * I)) volume a b := by
      intro a b y hy
      exact ContinuousOn.intervalIntegrable (hh.continuousOn.comp (by fun_prop)
        fun x _ => by simpa [upperHalfPlaneSet] using hy)
    have hcont_vert : ∀ (x a b : ℝ), 0 < a → 0 < b →
        IntervalIntegrable (fun y : ℝ => h (x + y * I)) volume a b := by
      intro x a b ha hb
      exact ContinuousOn.intervalIntegrable (hh.continuousOn.comp (by fun_prop)
        fun y hy => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le (lt_min ha hb) hy.1)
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
  let r : ℝ := min (δ / 2) (w₀.im / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hw₀)
  filter_upwards [Metric.ball_mem_nhds w₀ hr_pos] with w hw
  rw [Metric.mem_ball, Complex.dist_eq] at hw
  have hw_re : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
  have hw_im : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
  have hw_mem : w ∈ upperHalfPlaneSet := by
    have : |w.im - w₀.im| < w₀.im / 2 := lt_of_le_of_lt hw_im (lt_of_lt_of_le hw (min_le_right _ _))
    have hw₀_im : 0 < w₀.im := hw₀
    change 0 < w.im; linarith [(abs_lt.mp this).1]
  change ‖H w - H w₀ - (w - w₀) • h w₀‖ ≤ ε * ‖w - w₀‖
  rw [hrect w hw_mem]
  have hlin : h w₀ * (w - w₀) =
      (∫ _x : ℝ in w₀.re..w.re, h w₀) + I * (∫ _y : ℝ in w₀.im..w.im, h w₀) := by
    simp only [intervalIntegral.integral_const, Complex.real_smul]
    have hzw : w - w₀ = ((w.re - w₀.re : ℝ) : ℂ) + I * ((w.im - w₀.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzw]; ring
  have hcont1 : IntervalIntegrable (fun x : ℝ => h (x + w₀.im * I)) volume w₀.re w.re :=
    ContinuousOn.intervalIntegrable (hh.continuousOn.comp (by fun_prop)
      fun x _ => by simpa [upperHalfPlaneSet] using hw₀)
  have hcont2 : IntervalIntegrable (fun y : ℝ => h (w.re + y * I)) volume w₀.im w.im :=
    ContinuousOn.intervalIntegrable (hh.continuousOn.comp (by fun_prop)
      fun y hy => by simpa [upperHalfPlaneSet] using lt_of_lt_of_le (lt_min hw₀ hw_mem) hy.1)
  have hdiff_eq :
      ((∫ x : ℝ in w₀.re..w.re, h (x + w₀.im * I)) +
          I * (∫ y : ℝ in w₀.im..w.im, h (w.re + y * I))) - (w - w₀) • h w₀ =
      (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀)) +
        I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)) := by
    rw [smul_eq_mul, mul_comm (w - w₀), hlin,
      intervalIntegral.integral_sub hcont1 intervalIntegrable_const,
      intervalIntegral.integral_sub hcont2 intervalIntegrable_const]
    ring
  rw [hdiff_eq]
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
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]; linarith [hx.2]
        · rw [Set.uIoc_of_ge hle] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]; linarith [hx.1]
      linarith [lt_of_lt_of_le hw (min_le_left _ _)]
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
          rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]; linarith [hy.2]
        · rw [Set.uIoc_of_ge hle] at hy
          rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]; linarith [hy.1]
      linarith [lt_of_lt_of_le hw (min_le_left _ _)]
    rw [← Complex.dist_eq]; exact (hδ hdist).le
  have htri := norm_add_le (∫ x : ℝ in w₀.re..w.re, (h (x + w₀.im * I) - h w₀))
    (I * (∫ y : ℝ in w₀.im..w.im, (h (w.re + y * I) - h w₀)))
  rw [norm_mul, Complex.norm_I, one_mul] at htri
  nlinarith

/-- Explicit holomorphic branch `L(z) = log λ(z)` on `ℍ`, with `L'(z) = πi θ₄(z)⁴` and
`L(i) = -log 2`. -/
def L (z : ℍ) : ℂ :=
  -(Real.log 2 : ℂ) +
    ((∫ x : ℝ in (0 : ℝ)..z.re, π * I * theta4 (ofComplex (x + I)) ^ 4) +
      I * (∫ y : ℝ in (1 : ℝ)..z.im, π * I * theta4 (ofComplex (z.re + y * I)) ^ 4))

/-- The `S`-transformed logarithm `L_S(z) = L(-1/z) = log(1 - λ(z))`. -/
def L_S (z : ℍ) : ℂ := L (ModularGroup.S • z)

theorem L_I : L UpperHalfPlane.I = -(Real.log 2 : ℂ) := by
  simp [L]

/-- Derivative of `L`: `L'(z) = πi θ₄(z)⁴`. -/
theorem hasDerivAt_L (z : ℍ) :
    HasDerivAt (L ∘ ofComplex) (π * I * theta4 z ^ 4) (z : ℂ) := by
  let h : ℂ → ℂ := fun w => π * I * theta4 (ofComplex w) ^ 4
  have hh : DifferentiableOn ℂ h upperHalfPlaneSet :=
    (differentiableOn_theta4.pow 4).const_mul (π * I)
  have hH := hasDerivAt_rect_antideriv hh (z : ℂ) z.im_pos
  have hev : (L ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)]
      (fun w : ℂ => -(Real.log 2 : ℂ) +
        ((∫ x : ℝ in (0 : ℝ)..w.re, h (x + I)) +
          I * (∫ y : ℝ in (1 : ℝ)..w.im, h (w.re + y * I)))) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hcoe : (ofComplex w : ℂ) = w := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hre : (ofComplex w).re = w.re := by rw [← UpperHalfPlane.coe_re, hcoe]
    have him : (ofComplex w).im = w.im := by rw [← UpperHalfPlane.coe_im, hcoe]
    simp only [Function.comp_apply, L, h, hre, him]
  have hd := (hH.const_add (-(Real.log 2 : ℂ))).congr_of_eventuallyEq hev
  simpa [h, UpperHalfPlane.ofComplex_apply] using hd

theorem differentiableOn_L : DifferentiableOn ℂ (L ∘ ofComplex) upperHalfPlaneSet :=
  fun w hw => by
    have hcoe : (ofComplex w : ℂ) = w := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hd := hasDerivAt_L (ofComplex w)
    rw [hcoe] at hd
    exact hd.differentiableAt.differentiableWithinAt

/-- Derivative of `L_S`: `L_S'(z) = -πi θ₂(z)⁴`. -/
theorem hasDerivAt_L_S (z : ℍ) :
    HasDerivAt (L_S ∘ ofComplex) (-π * I * theta2 z ^ 4) (z : ℂ) := by
  have hS : HasDerivAt (fun w : ℂ => (-w)⁻¹) ((z : ℂ) ^ 2)⁻¹ (z : ℂ) := by
    have hz : (z : ℂ) ≠ 0 := z.ne_zero
    have h1 : HasDerivAt (fun w : ℂ => (-w)⁻¹) _ (z : ℂ) :=
      ((hasDerivAt_id (z : ℂ)).neg).inv (neg_ne_zero.mpr hz)
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    field_simp
  have hL := hasDerivAt_L (ModularGroup.S • z)
  have hScoe : ((ModularGroup.S • z : ℍ) : ℂ) = (-(z : ℂ))⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
  rw [hScoe] at hL
  have hcomp := hL.comp (z : ℂ) hS
  have hev : (L_S ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] ((L ∘ ofComplex) ∘ fun w : ℂ => (-w)⁻¹) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    have hw_ne : w ≠ 0 := fun h => by
      have : 0 < w.im := hw
      rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
    have hw_neg : (-w)⁻¹ ∈ upperHalfPlaneSet := by
      change 0 < (-w)⁻¹.im
      rw [Complex.inv_im, Complex.neg_im, neg_neg]
      exact div_pos hw (Complex.normSq_pos.mpr (neg_ne_zero.mpr hw_ne))
    have hS_eq : ModularGroup.S • ofComplex w = ofComplex (-w)⁻¹ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hw_neg,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    simp only [Function.comp_apply, L_S, hS_eq]
  have hd := hcomp.congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  rw [theta4_S_smul_pow_four]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp

theorem differentiableOn_L_S : DifferentiableOn ℂ (L_S ∘ ofComplex) upperHalfPlaneSet :=
  fun w hw => by
    have hcoe : (ofComplex w : ℂ) = w := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hd := hasDerivAt_L_S (ofComplex w)
    rw [hcoe] at hd
    exact hd.differentiableAt.differentiableWithinAt

private lemma eq_const_of_deriv_zero_on_upperHalfPlane {f : ℍ → ℂ} {c : ℂ}
    (hf : ∀ z : ℍ, HasDerivAt (f ∘ ofComplex) 0 (z : ℂ)) (z₀ : ℍ) (hz₀ : f z₀ = c) :
    ∀ z : ℍ, f z = c := by
  have hdiff : DifferentiableOn ℂ (f ∘ ofComplex) upperHalfPlaneSet := fun w hw => by
    have hcoe : (ofComplex w : ℂ) = w := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hd := hf (ofComplex w); rw [hcoe] at hd
    exact hd.differentiableAt.differentiableWithinAt
  intro z
  have h := (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero hdiff (fun w hw => by
    have hcoe : (ofComplex w : ℂ) = w := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have hd := hf (ofComplex w); rw [hcoe] at hd
    rw [fderivWithin_of_isOpen isOpen_upperHalfPlaneSet hw, hd.hasFDerivAt.fderiv]
    simp) z.im_pos z₀.im_pos
  simpa [UpperHalfPlane.ofComplex_apply, hz₀] using h

/-- `exp(L(z)) = λ(z)` everywhere on `ℍ`. -/
theorem cexp_L (z : ℍ) : cexp (L z) = lambda z := by
  have hI : lambda UpperHalfPlane.I = 1 / 2 := by
    have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_S_smul]; simp
    have h4 : theta4 UpperHalfPlane.I ^ 4 = theta2 UpperHalfPlane.I ^ 4 := by
      have h := theta4_S_smul_pow_four UpperHalfPlane.I
      rw [hSI] at h
      simpa using h
    have hj := jacobi_abstruse_identity UpperHalfPlane.I
    rw [h4] at hj
    unfold lambda
    rw [hj]
    have h2 : theta2 UpperHalfPlane.I ≠ 0 := theta2_ne_zero _
    field_simp; ring
  have hquot : ∀ w : ℍ, cexp (-L w) * lambda w = 1 := by
    refine eq_const_of_deriv_zero_on_upperHalfPlane (fun w => ?_) UpperHalfPlane.I ?_
    · have h1 := ((hasDerivAt_L w).neg).cexp
      have h2 := hasDerivAt_lambda w
      have hmul : HasDerivAt ((fun u => cexp (-L u) * lambda u) ∘ ofComplex) _ (w : ℂ) :=
        h1.mul h2
      refine hmul.congr_deriv ?_
      simp only [UpperHalfPlane.ofComplex_apply]
      ring
    · rw [L_I, hI, neg_neg, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
  have h := hquot z
  have hexp := Complex.exp_ne_zero (L z)
  rw [Complex.exp_neg] at h
  calc cexp (L z) = cexp (L z) * 1 := (mul_one _).symm
    _ = cexp (L z) * ((cexp (L z))⁻¹ * lambda z) := by rw [h]
    _ = lambda z := mul_inv_cancel_left₀ hexp _

/-- `exp(L_S(z)) = 1 - λ(z)` everywhere on `ℍ`. -/
theorem cexp_L_S (z : ℍ) : cexp (L_S z) = 1 - lambda z := by
  rw [L_S, cexp_L, lambda_S_smul]

/-- Reflection symmetry `L(-z̄) = conj(L(z))`. -/
theorem L_negConj (z : ℍ) : L (negConj z) = starRingEnd ℂ (L z) := by
  have hre : (negConj z).re = -z.re := by simp [negConj]
  have him : (negConj z).im = z.im := by simp [negConj]
  have hconj_pt : ∀ (a b : ℝ) (hb : 0 < b),
      ofComplex ((-a : ℝ) + b * I) = negConj (ofComplex ((a : ℝ) + b * I)) := by
    intro a b hb
    have hm1 : ((-a : ℝ) : ℂ) + b * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hb
    have hm2 : ((a : ℝ) : ℂ) + b * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hb
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm1, coe_negConj,
      UpperHalfPlane.ofComplex_apply_of_im_pos hm2]
    apply Complex.ext <;> simp
  have hint1 :
      (∫ x : ℝ in (0 : ℝ)..(-z.re), π * I * theta4 (ofComplex (x + I)) ^ 4) =
        starRingEnd ℂ (∫ x : ℝ in (0 : ℝ)..z.re, π * I * theta4 (ofComplex (x + I)) ^ 4) := by
    have h1 : (∫ x : ℝ in (0 : ℝ)..(-z.re), π * I * theta4 (ofComplex (x + I)) ^ 4) =
        ∫ x : ℝ in (0 : ℝ)..z.re, -(π * I * theta4 (ofComplex ((-x : ℝ) + I)) ^ 4) := by
      rw [intervalIntegral.integral_neg]
      have hsym := intervalIntegral.integral_symm (μ := volume)
        (f := fun x : ℝ => π * I * theta4 (ofComplex (x + I)) ^ 4) (-z.re) (0 : ℝ)
      have hcomp2 := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ => π * I * theta4 (ofComplex (x + I)) ^ 4) (a := (0 : ℝ)) (b := z.re)
      rw [neg_zero] at hcomp2
      rw [hsym, ← hcomp2]
    rw [h1]
    have hcongr : ∀ x : ℝ,
        -(π * I * theta4 (ofComplex ((-x : ℝ) + I)) ^ 4) =
          Complex.conjCLE.toContinuousLinearMap (π * I * theta4 (ofComplex ((x : ℝ) + I)) ^ 4) := by
      intro x
      have hp := hconj_pt x 1 zero_lt_one
      simp only [Complex.ofReal_one, one_mul] at hp
      rw [hp, theta4_negConj]
      simp [map_mul, map_pow]
    simp_rw [hcongr]
    have hint_c : IntervalIntegrable (fun x : ℝ => π * I * theta4 (ofComplex (x + I)) ^ 4)
        volume 0 z.re :=
      ContinuousOn.intervalIntegrable
        (((differentiableOn_theta4.pow 4).const_mul (π * I)).continuousOn.comp (by fun_prop)
          fun x _ => by simp [upperHalfPlaneSet])
    exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_c
  have hint2 :
      I * (∫ y : ℝ in (1 : ℝ)..z.im, π * I * theta4 (ofComplex ((-z.re : ℝ) + y * I)) ^ 4) =
        starRingEnd ℂ
          (I * (∫ y : ℝ in (1 : ℝ)..z.im, π * I * theta4 (ofComplex (z.re + y * I)) ^ 4)) := by
    rw [← intervalIntegral.integral_const_mul, map_mul, Complex.conj_I]
    have hint_v : IntervalIntegrable
        (fun y : ℝ => π * I * theta4 (ofComplex (z.re + y * I)) ^ 4) volume 1 z.im :=
      ContinuousOn.intervalIntegrable
        (((differentiableOn_theta4.pow 4).const_mul (π * I)).continuousOn.comp (by fun_prop)
          fun y hy => by
            simpa [upperHalfPlaneSet] using lt_of_lt_of_le (lt_min zero_lt_one z.im_pos) hy.1)
    have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_v
    change (∫ y : ℝ in (1 : ℝ)..z.im,
        I * (π * I * theta4 (ofComplex ((-z.re : ℝ) + y * I)) ^ 4)) =
      -I * Complex.conjCLE.toContinuousLinearMap
        (∫ y : ℝ in (1 : ℝ)..z.im, π * I * theta4 (ofComplex (z.re + y * I)) ^ 4)
    rw [← hcomm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hypos : 0 < y := lt_of_lt_of_le (lt_min zero_lt_one z.im_pos) hy.1
    rw [hconj_pt z.re y hypos, theta4_negConj]
    simp [map_mul, map_pow]
  simp only [L, hre, him, map_add, map_neg, Complex.conj_ofReal]
  rw [hint1, hint2]

/-- Reflection symmetry `L_S(-z̄) = conj(L_S(z))`. -/
theorem L_S_negConj (z : ℍ) : L_S (negConj z) = starRingEnd ℂ (L_S z) := by
  have hcomm : ModularGroup.S • negConj z = negConj (ModularGroup.S • z) := by
    apply UpperHalfPlane.ext
    have h1 : ((ModularGroup.S • negConj z : ℍ) : ℂ) = (-(negConj z : ℂ))⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]
    have h2 : ((ModularGroup.S • z : ℍ) : ℂ) = (-(z : ℂ))⁻¹ := by
      rw [UpperHalfPlane.modular_S_smul]
    rw [h1, coe_negConj, coe_negConj, h2]
    simp
  rw [L_S, hcomm, L_negConj, L_S]

/-- `L_S(i t) → 0` as `t → ∞`. -/
theorem tendsto_L_S_imPt :
    Tendsto (fun t : ℝ => L_S (ofComplex (I * t))) atTop (𝓝 0) := by
  have hreal : ∀ t : ℝ, 0 < t → (L_S (ofComplex (I * t))).im = 0 := by
    intro t ht
    have hm : (I * (t : ℂ)) ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet, ht]
    have hnc : negConj (ofComplex (I * t)) = ofComplex (I * t) := by
      apply UpperHalfPlane.ext
      rw [coe_negConj, UpperHalfPlane.ofComplex_apply_of_im_pos hm]
      simp
    have h := L_S_negConj (ofComplex (I * t))
    rw [hnc] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hlam : Tendsto (fun t : ℝ => lambda (ofComplex (I * t))) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => ofComplex (I * t)) atTop atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hm : (I * (t : ℂ)) ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet, ht]
      simp [Function.comp_apply, ← UpperHalfPlane.coe_im,
        UpperHalfPlane.ofComplex_apply_of_im_pos hm]
    have h2 : Tendsto (fun z : ℍ => theta2 z ^ 4) atImInfty (𝓝 0) := by
      simpa using tendsto_theta2_atImInfty.pow 4
    have h3 : Tendsto (fun z : ℍ => theta3 z ^ 4) atImInfty (𝓝 1) := by
      simpa using tendsto_theta3_atImInfty.pow 4
    have hdiv := h2.div h3 one_ne_zero
    simpa [Function.comp_def, lambda] using hdiv.comp ht
  have hexp_re : Tendsto (fun t : ℝ => Real.exp (L_S (ofComplex (I * t))).re) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => (1 - lambda (ofComplex (I * t))).re) atTop (𝓝 1) := by
      have hsub : Tendsto (fun t : ℝ => (1 : ℂ) - lambda (ofComplex (I * t))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hlam
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 1).comp hsub
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← cexp_L_S, Complex.exp_re, hreal t ht, Real.cos_zero, mul_one]
  have hre_tendsto : Tendsto (fun t : ℝ => (L_S (ofComplex (I * t))).re) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hexp_re
    simpa [Function.comp_def, Real.log_exp, Real.log_one] using hlog
  have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
  rw [h0]
  refine (Complex.continuous_ofReal.tendsto 0 |>.comp hre_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  apply Complex.ext
  · simp
  · simp [hreal t ht]

/-- Exponential decay `‖L_S(z)‖ ≤ 81 exp(-π Im z)` on `{Im z ≥ 1/2}`. -/
theorem norm_L_S_le_of_half_le {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ‖L_S z‖ ≤ 81 * Real.exp (-π * z.im) := by
  have hlim_vert : Tendsto (fun T : ℝ => L_S (ofComplex ((z.re : ℂ) + T * I))) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun T : ℝ => L_S (ofComplex ((z.re : ℂ) + T * I)) -
        L_S (ofComplex (I * T))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
            (by linarith [Real.pi_pos] : -π < 0) tendsto_id)).const_mul (81 * π * |z.re|))
      filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with T hT
      have hTpos : 0 < T := by linarith
      have hftc : L_S (ofComplex ((z.re : ℂ) + T * I)) - L_S (ofComplex (I * T)) =
          ∫ x : ℝ in (0 : ℝ)..z.re, (-π * I * theta2 (ofComplex (x + T * I)) ^ 4) := by
        have hg : ∀ x ∈ Set.uIcc (0 : ℝ) z.re,
            HasDerivAt (fun t : ℝ => L_S (ofComplex ((t : ℂ) + T * I)))
              (-π * I * theta2 (ofComplex (x + T * I)) ^ 4) x := by
          intro x _
          have hm : (x : ℂ) + T * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hTpos
          have hcoe : (ofComplex ((x : ℂ) + T * I) : ℂ) = (x : ℂ) + T * I := by
            rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]
          have hd := hasDerivAt_L_S (ofComplex ((x : ℂ) + T * I))
          rw [hcoe] at hd
          have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + T * I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (T * I)
          have hcomp : HasDerivAt ((L_S ∘ ofComplex) ∘ fun t : ℝ => (t : ℂ) + T * I) _ x :=
            hd.comp x hlin
          simpa [Function.comp_def] using hcomp
        have hint : IntervalIntegrable
            (fun x : ℝ => -π * I * theta2 (ofComplex (x + T * I)) ^ 4) volume 0 z.re :=
          ContinuousOn.intervalIntegrable
            (((differentiableOn_theta2.pow 4).const_mul (-π * I)).continuousOn.comp (by fun_prop)
              fun x _ => by simpa [upperHalfPlaneSet] using hTpos)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
        simpa [zero_add, mul_comm I (T : ℂ)] using h.symm
      rw [hftc]
      have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) z.re,
          ‖-π * I * theta2 (ofComplex (x + T * I)) ^ 4‖ ≤ 81 * π * Real.exp (-π * T) := by
        intro x _
        have hm : (x : ℂ) + T * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hTpos
        have him : (ofComplex ((x : ℂ) + T * I)).im = T := by
          rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos hm]; simp
        have h2 := (norm_theta2_pow_four_bounds_of_half_le (by rw [him]; exact hT)).2
        rw [him] at h2
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one]
        nlinarith [Real.pi_pos]
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [sub_zero] at hni
      have hexp : Real.exp (-π * T) = Real.exp (-(π * T)) := by rw [neg_mul]
      rw [hexp] at hni
      calc ‖∫ x : ℝ in (0 : ℝ)..z.re, -π * I * theta2 (ofComplex (x + T * I)) ^ 4‖
          ≤ 81 * π * Real.exp (-(π * T)) * |z.re| := hni
        _ = 81 * π * |z.re| * Real.exp (-(π * T)) := by ring
    have hsum := hdiff.add tendsto_L_S_imPt
    simpa using hsum
  have hle_T : ∀ T : ℝ, z.im ≤ T →
      ‖L_S z - L_S (ofComplex ((z.re : ℂ) + T * I))‖ ≤ 81 * Real.exp (-π * z.im) := by
    intro T hT
    have hftc : L_S (ofComplex ((z.re : ℂ) + T * I)) - L_S z =
        ∫ y : ℝ in z.im..T, π * theta2 (ofComplex ((z.re : ℂ) + y * I)) ^ 4 := by
      have hg : ∀ y ∈ Set.uIcc z.im T,
          HasDerivAt (fun t : ℝ => L_S (ofComplex ((z.re : ℂ) + t * I)))
            (π * theta2 (ofComplex ((z.re : ℂ) + y * I)) ^ 4) y := by
        intro y hy
        have hy_ge : z.im ≤ y := by rw [Set.uIcc_of_le hT] at hy; exact hy.1
        have hypos : 0 < y := lt_of_lt_of_le z.im_pos hy_ge
        have hm : (z.re : ℂ) + y * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hypos
        have hcoe : (ofComplex ((z.re : ℂ) + y * I) : ℂ) = (z.re : ℂ) + y * I := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]
        have hd := hasDerivAt_L_S (ofComplex ((z.re : ℂ) + y * I))
        rw [hcoe] at hd
        have hlin : HasDerivAt (fun t : ℝ => (z.re : ℂ) + (t : ℂ) * I) I y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (z.re : ℂ)
        have hcomp : HasDerivAt ((L_S ∘ ofComplex) ∘ fun t : ℝ => (z.re : ℂ) + (t : ℂ) * I) _ y :=
          hd.comp y hlin
        refine hcomp.congr_deriv ?_
        have hI2 : I * I = -1 := Complex.I_mul_I
        linear_combination -(π : ℂ) * theta2 (ofComplex ((z.re : ℂ) + y * I)) ^ 4 * hI2
      have hint : IntervalIntegrable
          (fun y : ℝ => π * theta2 (ofComplex ((z.re : ℂ) + y * I)) ^ 4) volume z.im T :=
        ContinuousOn.intervalIntegrable
          (((differentiableOn_theta2.pow 4).const_mul (π : ℂ)).continuousOn.comp (by fun_prop)
            fun y hy => by
              rw [Set.uIcc_of_le hT] at hy
              simpa [upperHalfPlaneSet] using lt_of_lt_of_le z.im_pos hy.1)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
      have hz_eq : ofComplex ((z.re : ℂ) + z.im * I) = z := by
        apply UpperHalfPlane.ext
        have hm : (z.re : ℂ) + z.im * I ∈ upperHalfPlaneSet := by
          simpa [upperHalfPlaneSet] using z.im_pos
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]
        exact Complex.re_add_im (z : ℂ)
      simpa [hz_eq] using h.symm
    rw [norm_sub_rev, hftc]
    have hint_bd : IntervalIntegrable (fun y : ℝ => 81 * π * Real.exp (-π * y)) volume z.im T :=
      (by fun_prop : Continuous fun y : ℝ => 81 * π * Real.exp (-π * y)).intervalIntegrable _ _
    have hnorm_le : ‖∫ y : ℝ in z.im..T, π * theta2 (ofComplex ((z.re : ℂ) + y * I)) ^ 4‖ ≤
        ∫ y : ℝ in z.im..T, 81 * π * Real.exp (-π * y) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
      refine intervalIntegral.integral_mono_on hT ?_ hint_bd fun y hy => ?_
      · exact (ContinuousOn.norm (((differentiableOn_theta2.pow 4).const_mul
          (π : ℂ)).continuousOn.comp (by fun_prop) fun y hy => by
            rw [Set.uIcc_of_le hT] at hy
            simpa [upperHalfPlaneSet] using lt_of_lt_of_le z.im_pos hy.1)).intervalIntegrable
      · have hypos : 0 < y := lt_of_lt_of_le z.im_pos hy.1
        have hm : (z.re : ℂ) + y * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hypos
        have him : (ofComplex ((z.re : ℂ) + y * I)).im = y := by
          rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos hm]; simp
        have h2 := (norm_theta2_pow_four_bounds_of_half_le (by rw [him]; linarith [hy.1])).2
        rw [him] at h2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        nlinarith [Real.pi_pos]
    have hval : ∫ y : ℝ in z.im..T, 81 * π * Real.exp (-π * y) =
        81 * Real.exp (-π * z.im) - 81 * Real.exp (-π * T) := by
      have hg : ∀ y ∈ Set.uIcc z.im T,
          HasDerivAt (fun t : ℝ => -81 * Real.exp (-π * t)) (81 * π * Real.exp (-π * y)) y := by
        intro y _
        have h1 : HasDerivAt (fun t : ℝ => -π * t) (-π) y := by
          simpa using (hasDerivAt_id y).const_mul (-π)
        have h2 : HasDerivAt (fun t : ℝ => -81 * Real.exp (-π * t)) _ y :=
          (h1.exp).const_mul (-81 : ℝ)
        exact h2.congr_deriv (by ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint_bd
      linarith
    rw [hval] at hnorm_le
    linarith [Real.exp_pos (-π * T)]
  have hlim_norm : Tendsto (fun T : ℝ => ‖L_S z - L_S (ofComplex ((z.re : ℂ) + T * I))‖)
      atTop (𝓝 ‖L_S z‖) := by
    simpa using (tendsto_const_nhds.sub hlim_vert).norm
  exact le_of_tendsto hlim_norm (by
    filter_upwards [eventually_ge_atTop z.im] with T hT
    exact hle_T T hT)

/-- Anti-periodicity of `L_S`: `L_S(z + 1) = -L_S(z)`. -/
theorem L_S_vadd_one (z : ℍ) : L_S ((1 : ℝ) +ᵥ z) = -L_S z := by
  have hconst : ∀ w : ℍ, L_S ((1 : ℝ) +ᵥ w) + L_S w = L_S ((1 : ℝ) +ᵥ UpperHalfPlane.I) +
      L_S UpperHalfPlane.I := by
    refine eq_const_of_deriv_zero_on_upperHalfPlane (fun w => ?_) UpperHalfPlane.I rfl
    have hshift : HasDerivAt (fun u : ℂ => L_S ((1 : ℝ) +ᵥ ofComplex u))
        (-π * I * theta2 ((1 : ℝ) +ᵥ w) ^ 4) (w : ℂ) := by
      have hd := hasDerivAt_L_S ((1 : ℝ) +ᵥ w)
      have hcoe : (((1 : ℝ) +ᵥ w : ℍ) : ℂ) = (1 : ℂ) + (w : ℂ) := by
        simp [UpperHalfPlane.coe_vadd]
      rw [hcoe] at hd
      have hlin : HasDerivAt (fun u : ℂ => (1 : ℂ) + u) 1 (w : ℂ) := by
        simpa using (hasDerivAt_id (w : ℂ)).const_add (1 : ℂ)
      have hcomp := hd.comp (w : ℂ) hlin
      have hev : (fun u : ℂ => L_S ((1 : ℝ) +ᵥ ofComplex u)) =ᶠ[𝓝 (w : ℂ)]
          ((L_S ∘ ofComplex) ∘ fun u : ℂ => (1 : ℂ) + u) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds w.im_pos] with u hu
        have hu1 : (1 : ℂ) + u ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hu
        have heq : (1 : ℝ) +ᵥ ofComplex u = ofComplex ((1 : ℂ) + u) := by
          apply UpperHalfPlane.ext
          rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hu,
            UpperHalfPlane.ofComplex_apply_of_im_pos hu1]
          simp
        simp only [Function.comp_apply, heq]
      simpa using hcomp.congr_of_eventuallyEq hev
    have hadd : HasDerivAt ((fun u => L_S ((1 : ℝ) +ᵥ u) + L_S u) ∘ ofComplex) _ (w : ℂ) :=
      hshift.add (hasDerivAt_L_S w)
    refine hadd.congr_deriv ?_
    rw [theta2_pow_four_vadd_one]; ring
  set c := L_S ((1 : ℝ) +ᵥ UpperHalfPlane.I) + L_S UpperHalfPlane.I
  have hc0 : c = 0 := by
    have ht : Tendsto (fun t : ℝ => L_S ((1 : ℝ) +ᵥ ofComplex (I * t)) +
        L_S (ofComplex (I * t))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
            (by linarith [Real.pi_pos] : -π < 0) tendsto_id)).const_mul 162)
      filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with t ht
      have hpos : 0 < t := by linarith
      have hm : (I * (t : ℂ)) ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet, hpos]
      have him : (ofComplex (I * t)).im = t := by
        rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos hm]; simp
      have h1 := norm_L_S_le_of_half_le (z := (1 : ℝ) +ᵥ ofComplex (I * t))
        (by rw [UpperHalfPlane.vadd_im, him]; exact ht)
      have h2 := norm_L_S_le_of_half_le (z := ofComplex (I * t)) (by rw [him]; exact ht)
      rw [UpperHalfPlane.vadd_im, him] at h1
      rw [him] at h2
      rw [neg_mul] at h1 h2
      exact (norm_add_le _ _).trans (by linarith)
    have htc : Tendsto (fun t : ℝ => L_S ((1 : ℝ) +ᵥ ofComplex (I * t)) +
        L_S (ofComplex (I * t))) atTop (𝓝 c) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htc ht
  have hz := hconst z
  rw [hc0] at hz
  linear_combination hz

/-- Translation law for `L`: `L(z + 1) = L(z) - L_S(z) + πi`. -/
theorem L_vadd_one (z : ℍ) : L ((1 : ℝ) +ᵥ z) = L z - L_S z + π * I := by
  have hconst : ∀ w : ℍ, L ((1 : ℝ) +ᵥ w) - L w + L_S w =
      L ((1 : ℝ) +ᵥ UpperHalfPlane.I) - L UpperHalfPlane.I + L_S UpperHalfPlane.I := by
    refine eq_const_of_deriv_zero_on_upperHalfPlane (fun w => ?_) UpperHalfPlane.I rfl
    have hshift : HasDerivAt (fun u : ℂ => L ((1 : ℝ) +ᵥ ofComplex u))
        (π * I * theta4 ((1 : ℝ) +ᵥ w) ^ 4) (w : ℂ) := by
      have hd := hasDerivAt_L ((1 : ℝ) +ᵥ w)
      have hcoe : (((1 : ℝ) +ᵥ w : ℍ) : ℂ) = (1 : ℂ) + (w : ℂ) := by
        simp [UpperHalfPlane.coe_vadd]
      rw [hcoe] at hd
      have hlin : HasDerivAt (fun u : ℂ => (1 : ℂ) + u) 1 (w : ℂ) := by
        simpa using (hasDerivAt_id (w : ℂ)).const_add (1 : ℂ)
      have hcomp := hd.comp (w : ℂ) hlin
      have hev : (fun u : ℂ => L ((1 : ℝ) +ᵥ ofComplex u)) =ᶠ[𝓝 (w : ℂ)]
          ((L ∘ ofComplex) ∘ fun u : ℂ => (1 : ℂ) + u) := by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds w.im_pos] with u hu
        have hu1 : (1 : ℂ) + u ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hu
        have heq : (1 : ℝ) +ᵥ ofComplex u = ofComplex ((1 : ℂ) + u) := by
          apply UpperHalfPlane.ext
          rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hu,
            UpperHalfPlane.ofComplex_apply_of_im_pos hu1]
          simp
        simp only [Function.comp_apply, heq]
      simpa using hcomp.congr_of_eventuallyEq hev
    have hd : HasDerivAt ((fun u => L ((1 : ℝ) +ᵥ u) - L u + L_S u) ∘ ofComplex) _ (w : ℂ) :=
      (hshift.sub (hasDerivAt_L w)).add (hasDerivAt_L_S w)
    refine hd.congr_deriv ?_
    rw [theta4_vadd_one]
    have hj := jacobi_abstruse_identity w
    linear_combination π * I * hj
  set c := L ((1 : ℝ) +ᵥ UpperHalfPlane.I) - L UpperHalfPlane.I + L_S UpperHalfPlane.I
  have hc : c = π * I := by
    have hlim_diff : Tendsto (fun t : ℝ => L ((1 : ℝ) +ᵥ ofComplex (I * t)) -
        L (ofComplex (I * t))) atTop (𝓝 (π * I)) := by
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' ?_ (by
        simpa [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
            (by linarith [Real.pi_pos] : -π < 0) tendsto_id)).const_mul (200 * π))
      filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with t ht
      have hpos : 0 < t := by linarith
      have hftc : L ((1 : ℝ) +ᵥ ofComplex (I * t)) - L (ofComplex (I * t)) =
          ∫ x : ℝ in (0 : ℝ)..1, π * I * theta4 (ofComplex (x + t * I)) ^ 4 := by
        have hg : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => L (ofComplex ((s : ℂ) + t * I)))
              (π * I * theta4 (ofComplex (x + t * I)) ^ 4) x := by
          intro x _
          have hm : (x : ℂ) + t * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hpos
          have hcoe : (ofComplex ((x : ℂ) + t * I) : ℂ) = (x : ℂ) + t * I := by
            rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]
          have hd := hasDerivAt_L (ofComplex ((x : ℂ) + t * I))
          rw [hcoe] at hd
          have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) + t * I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (t * I)
          have hcomp : HasDerivAt ((L ∘ ofComplex) ∘ fun s : ℝ => (s : ℂ) + t * I) _ x :=
            hd.comp x hlin
          simpa [Function.comp_def] using hcomp
        have hint : IntervalIntegrable
            (fun x : ℝ => π * I * theta4 (ofComplex (x + t * I)) ^ 4) volume 0 1 :=
          ContinuousOn.intervalIntegrable
            (((differentiableOn_theta4.pow 4).const_mul (π * I)).continuousOn.comp
              (f := fun x : ℝ => (x : ℂ) + (t : ℂ) * I) (by fun_prop)
              fun x _ => by simpa [upperHalfPlaneSet] using hpos)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
        have hm0 : (I * (t : ℂ)) ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet, hpos]
        have hm1 : (1 : ℂ) + t * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hpos
        have h1eq : (1 : ℝ) +ᵥ ofComplex (I * t) = ofComplex ((1 : ℂ) + t * I) := by
          apply UpperHalfPlane.ext
          rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hm0,
            UpperHalfPlane.ofComplex_apply_of_im_pos hm1]
          simp [mul_comm]
        have h0eq : ofComplex ((0 : ℂ) + (t : ℂ) * I) = ofComplex (I * t) := by
          congr 1; simp [mul_comm]
        rw [h1eq, ← h0eq]
        simpa using h.symm
      rw [hftc]
      have hint1 : IntervalIntegrable
          (fun x : ℝ => π * I * theta4 (ofComplex (x + t * I)) ^ 4) volume 0 1 :=
        ContinuousOn.intervalIntegrable
          (((differentiableOn_theta4.pow 4).const_mul (π * I)).continuousOn.comp
            (f := fun x : ℝ => (x : ℂ) + (t : ℂ) * I) (by fun_prop)
            fun x _ => by simpa [upperHalfPlaneSet] using hpos)
      have hsub : (∫ x : ℝ in (0 : ℝ)..1, π * I * theta4 (ofComplex (x + t * I)) ^ 4) - π * I =
          ∫ x : ℝ in (0 : ℝ)..1, (π * I * theta4 (ofComplex (x + t * I)) ^ 4 - π * I) := by
        rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const]
        simp
      rw [hsub]
      have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
          ‖π * I * theta4 (ofComplex (x + t * I)) ^ 4 - π * I‖ ≤
            200 * π * Real.exp (-(π * t)) := by
        intro x _
        have hm : (x : ℂ) + t * I ∈ upperHalfPlaneSet := by simpa [upperHalfPlaneSet] using hpos
        have him : (ofComplex ((x : ℂ) + t * I)).im = t := by
          rw [← UpperHalfPlane.coe_im, UpperHalfPlane.ofComplex_apply_of_im_pos hm]; simp
        set w := ofComplex ((x : ℂ) + t * I)
        have hw4 : ‖theta4 w - 1‖ ≤ 3 * Real.exp (-π * t) := by
          simpa [him] using norm_theta4_sub_one_le_of_half_le (z := w) (by rw [him]; exact ht)
        have hw4b : ‖theta4 w‖ ≤ 2 :=
          (norm_theta4_bounds_of_half_le (z := w) (by rw [him]; exact ht)).2
        have heq : π * I * theta4 w ^ 4 - π * I =
            π * I * ((theta4 w - 1) * (theta4 w ^ 3 + theta4 w ^ 2 + theta4 w + 1)) := by ring
        rw [heq, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        have hpoly : ‖theta4 w ^ 3 + theta4 w ^ 2 + theta4 w + 1‖ ≤ 15 := by
          have h1 := norm_add_le (theta4 w ^ 3 + theta4 w ^ 2 + theta4 w) 1
          have h2 := norm_add_le (theta4 w ^ 3 + theta4 w ^ 2) (theta4 w)
          have h3 := norm_add_le (theta4 w ^ 3) (theta4 w ^ 2)
          rw [norm_one] at h1
          rw [norm_pow, norm_pow] at h3
          have hp2 : ‖theta4 w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (theta4 w)]
          have hp3 : ‖theta4 w‖ ^ 3 ≤ 8 := by nlinarith [norm_nonneg (theta4 w)]
          linarith
        have hprod : ‖theta4 w - 1‖ * ‖theta4 w ^ 3 + theta4 w ^ 2 + theta4 w + 1‖ ≤
            (3 * Real.exp (-π * t)) * 15 := by gcongr
        rw [neg_mul] at hprod
        nlinarith [Real.pi_pos, Real.exp_pos (-(π * t))]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hsum := hlim_diff.add tendsto_L_S_imPt
    rw [add_zero] at hsum
    have htc : Tendsto (fun t : ℝ => L ((1 : ℝ) +ᵥ ofComplex (I * t)) -
        L (ofComplex (I * t)) + L_S (ofComplex (I * t))) atTop (𝓝 c) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htc hsum
  have hz := hconst z
  rw [hc] at hz
  linear_combination hz

/-- `L(z) - πi z` is `2`-periodic. -/
theorem L_sub_pi_I_mul_vadd_two (z : ℍ) :
    L ((2 : ℝ) +ᵥ z) - π * I * (((2 : ℝ) +ᵥ z : ℍ) : ℂ) = L z - π * I * (z : ℂ) := by
  have h2 : ((2 : ℝ) +ᵥ z : ℍ) = (1 : ℝ) +ᵥ ((1 : ℝ) +ᵥ z) := by
    apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
  rw [h2, L_vadd_one, L_vadd_one, L_S_vadd_one]
  simp only [UpperHalfPlane.coe_vadd]
  push_cast
  ring

/-- `L(z) - πi z` is uniformly bounded on `{Im z ≥ 1/2}`. -/
theorem exists_bound_L_sub_pi_I_mul_of_half_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, 1 / 2 ≤ z.im → ‖L z - π * I * (z : ℂ)‖ ≤ C := by
  let g : ℍ → ℂ := fun z => L z - π * I * (z : ℂ)
  have hg_per : ∀ (n : ℤ) (z : ℍ), g (((2 * (n : ℝ)) : ℝ) +ᵥ z) = g z := by
    intro n
    induction n using Int.induction_on with
    | zero => intro z; simp [g]
    | succ k ih =>
      intro z
      have h1 : (((2 * (((k : ℤ) + 1 : ℤ) : ℝ)) : ℝ) +ᵥ z : ℍ) =
          (2 : ℝ) +ᵥ (((2 * ((k : ℤ) : ℝ)) : ℝ) +ᵥ z) := by
        apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
      rw [h1]
      exact (L_sub_pi_I_mul_vadd_two _).trans (ih z)
    | pred k ih =>
      intro z
      have h1 : (2 : ℝ) +ᵥ (((2 * ((-(k : ℤ) - 1 : ℤ) : ℝ)) : ℝ) +ᵥ z : ℍ) =
          (((2 * ((-(k : ℤ) : ℤ) : ℝ)) : ℝ) +ᵥ z) := by
        apply UpperHalfPlane.ext; simp [UpperHalfPlane.coe_vadd]; ring
      have h2 : g ((2 : ℝ) +ᵥ (((2 * ((-(k : ℤ) - 1 : ℤ) : ℝ)) : ℝ) +ᵥ z)) =
          g (((2 * ((-(k : ℤ) - 1 : ℤ) : ℝ)) : ℝ) +ᵥ z) :=
        L_sub_pi_I_mul_vadd_two _
      rw [h1] at h2
      exact h2.symm.trans (ih z)
  have hcont : ContinuousOn (fun x : ℝ => g (ofComplex ((x : ℂ) + (1 / 2 : ℝ) * I)))
      (Set.Icc (0 : ℝ) 2) := by
    refine ContinuousOn.sub ?_ ?_
    · exact differentiableOn_L.continuousOn.comp (by fun_prop) fun x _ => by
        simp [upperHalfPlaneSet]
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.congr (f := fun x : ℝ => (x : ℂ) + (1 / 2 : ℝ) * I) (by fun_prop) ?_
      intro x _
      have hm : (x : ℂ) + (1 / 2 : ℝ) * I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
      change (ofComplex ((x : ℂ) + (1 / 2 : ℝ) * I) : ℂ) = (x : ℂ) + (1 / 2 : ℝ) * I
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M0 0 + 100, by positivity, fun z hz => ?_⟩
  let n : ℤ := ⌊z.re / 2⌋
  let z0 : ℍ := ((-(2 * (n : ℝ)) : ℝ) +ᵥ z)
  have hz0_im : z0.im = z.im := by simp [z0, UpperHalfPlane.vadd_im]
  have hz0_re : z0.re ∈ Set.Icc (0 : ℝ) 2 := by
    have h1 : (n : ℝ) ≤ z.re / 2 := Int.floor_le (z.re / 2)
    have h2 : z.re / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (z.re / 2)
    have hre : z0.re = z.re - 2 * (n : ℝ) := by simp [z0, UpperHalfPlane.vadd_re]; ring
    rw [hre]; constructor <;> linarith
  have hgz : g z = g z0 := by
    have hshift : z = ((2 * (n : ℝ)) +ᵥ z0) := by
      apply UpperHalfPlane.ext; simp [z0]
    rw [hshift, hg_per n z0]
  rw [show L z - π * I * (z : ℂ) = g z from rfl, hgz]
  let zbase : ℍ := ofComplex ((z0.re : ℂ) + (1 / 2 : ℝ) * I)
  have hbase_bd : ‖g zbase‖ ≤ max M0 0 := (hM0 z0.re hz0_re).trans (le_max_left _ _)
  have hle_im : 1 / 2 ≤ z0.im := by linarith
  have hcont_integrand : ContinuousOn
      (fun y : ℝ => -π * (theta4 (ofComplex ((z0.re : ℂ) + y * I)) ^ 4 - 1))
      (Set.uIcc (1 / 2 : ℝ) z0.im) := by
    have hdiff_c : DifferentiableOn ℂ (fun w : ℂ => -π * (theta4 (ofComplex w) ^ 4 - 1))
        upperHalfPlaneSet :=
      ((differentiableOn_theta4.pow 4).sub (differentiableOn_const (1 : ℂ))).const_mul (-π : ℂ)
    exact hdiff_c.continuousOn.comp (by fun_prop) fun y hy => by
      rw [Set.uIcc_of_le hle_im] at hy
      simpa [upperHalfPlaneSet] using (by linarith [hy.1] : 0 < y)
  have hdiff_bd : ‖g z0 - g zbase‖ ≤ 100 := by
    have hftc : g z0 - g zbase =
        ∫ y : ℝ in (1 / 2 : ℝ)..z0.im,
          -π * (theta4 (ofComplex ((z0.re : ℂ) + y * I)) ^ 4 - 1) := by
      have hg' : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) z0.im,
          HasDerivAt (fun t : ℝ => g (ofComplex ((z0.re : ℂ) + t * I)))
            (-π * (theta4 (ofComplex ((z0.re : ℂ) + y * I)) ^ 4 - 1)) y := by
        intro y hy
        have hy_ge : 1 / 2 ≤ y := by rw [Set.uIcc_of_le hle_im] at hy; exact hy.1
        have hypos : 0 < y := by linarith
        have hm : (z0.re : ℂ) + y * I ∈ upperHalfPlaneSet := by
          simpa [upperHalfPlaneSet] using hypos
        have hcoe : (ofComplex ((z0.re : ℂ) + y * I) : ℂ) = (z0.re : ℂ) + y * I := by
          rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]
        have hdL := hasDerivAt_L (ofComplex ((z0.re : ℂ) + y * I))
        rw [hcoe] at hdL
        have hlin : HasDerivAt (fun t : ℝ => (z0.re : ℂ) + (t : ℂ) * I) I y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (z0.re : ℂ)
        have h1 : HasDerivAt ((L ∘ ofComplex) ∘ fun t : ℝ => (z0.re : ℂ) + (t : ℂ) * I) _ y :=
          hdL.comp y hlin
        have h2 : HasDerivAt
            (fun t : ℝ => π * I * (ofComplex ((z0.re : ℂ) + (t : ℂ) * I) : ℂ))
            (π * I * I) y := by
          have hev : (fun t : ℝ => π * I * (ofComplex ((z0.re : ℂ) + (t : ℂ) * I) : ℂ)) =ᶠ[𝓝 y]
              (fun t : ℝ => π * I * ((z0.re : ℂ) + (t : ℂ) * I)) := by
            filter_upwards [Ioi_mem_nhds hypos] with t ht
            have hmt : (z0.re : ℂ) + (t : ℂ) * I ∈ upperHalfPlaneSet := by
              simpa [upperHalfPlaneSet] using ht
            rw [UpperHalfPlane.ofComplex_apply_of_im_pos hmt]
          exact (hlin.const_mul (π * I)).congr_of_eventuallyEq hev
        have hsub : HasDerivAt (fun t : ℝ => g (ofComplex ((z0.re : ℂ) + (t : ℂ) * I))) _ y :=
          h1.sub h2
        refine hsub.congr_deriv ?_
        have hI2 : I * I = -1 := Complex.I_mul_I
        linear_combination (π : ℂ) * (theta4 (ofComplex ((z0.re : ℂ) + y * I)) ^ 4 - 1) * hI2
      have h :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt hg' hcont_integrand.intervalIntegrable
      have hz0_eq : ofComplex ((z0.re : ℂ) + z0.im * I) = z0 := by
        apply UpperHalfPlane.ext
        have hm : (z0.re : ℂ) + z0.im * I ∈ upperHalfPlaneSet := by
          simpa [upperHalfPlaneSet] using z0.im_pos
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]
        exact Complex.re_add_im (z0 : ℂ)
      simpa [hz0_eq, zbase] using h.symm
    rw [hftc]
    have hint_bd : IntervalIntegrable
        (fun y : ℝ => 45 * π * Real.exp (-π * y)) volume (1 / 2) z0.im :=
      (by fun_prop : Continuous fun y : ℝ => 45 * π * Real.exp (-π * y)).intervalIntegrable _ _
    have hni : ‖∫ y : ℝ in (1 / 2 : ℝ)..z0.im,
          -π * (theta4 (ofComplex ((z0.re : ℂ) + y * I)) ^ 4 - 1)‖ ≤
        ∫ y : ℝ in (1 / 2 : ℝ)..z0.im, 45 * π * Real.exp (-π * y) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hle_im).trans ?_
      refine intervalIntegral.integral_mono_on hle_im hcont_integrand.norm.intervalIntegrable
        hint_bd fun y hy => ?_
      have hypos : 0 < y := by linarith [hy.1]
      have hm : (z0.re : ℂ) + y * I ∈ upperHalfPlaneSet := by
        simpa [upperHalfPlaneSet] using hypos
      set w := ofComplex ((z0.re : ℂ) + y * I)
      have him : w.im = y := by
        change (ofComplex ((z0.re : ℂ) + y * I) : ℂ).im = y
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hm]; simp
      have hw4 := norm_theta4_sub_one_le_of_half_le (z := w) (by rw [him]; exact hy.1)
      have hw4b := (norm_theta4_bounds_of_half_le (z := w) (by rw [him]; exact hy.1)).2
      rw [him] at hw4
      have heq : theta4 w ^ 4 - 1 =
          (theta4 w - 1) * (theta4 w ^ 3 + theta4 w ^ 2 + theta4 w + 1) := by ring
      rw [heq, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, norm_mul]
      have hpoly : ‖theta4 w ^ 3 + theta4 w ^ 2 + theta4 w + 1‖ ≤ 15 := by
        have h1 := norm_add_le (theta4 w ^ 3 + theta4 w ^ 2 + theta4 w) 1
        have h2 := norm_add_le (theta4 w ^ 3 + theta4 w ^ 2) (theta4 w)
        have h3 := norm_add_le (theta4 w ^ 3) (theta4 w ^ 2)
        rw [norm_one] at h1
        rw [norm_pow, norm_pow] at h3
        have hp2 : ‖theta4 w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (theta4 w)]
        have hp3 : ‖theta4 w‖ ^ 3 ≤ 8 := by nlinarith [norm_nonneg (theta4 w)]
        linarith
      have hprod : ‖theta4 w - 1‖ * ‖theta4 w ^ 3 + theta4 w ^ 2 + theta4 w + 1‖ ≤
          (3 * Real.exp (-π * y)) * 15 := by gcongr
      nlinarith [Real.pi_pos]
    have hval : ∫ y : ℝ in (1 / 2 : ℝ)..z0.im, 45 * π * Real.exp (-π * y) =
        45 * Real.exp (-π * (1 / 2)) - 45 * Real.exp (-π * z0.im) := by
      have hg' : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) z0.im,
          HasDerivAt (fun t : ℝ => -45 * Real.exp (-π * t)) (45 * π * Real.exp (-π * y)) y := by
        intro y _
        have h1 : HasDerivAt (fun t : ℝ => -π * t) (-π) y := by
          simpa using (hasDerivAt_id y).const_mul (-π)
        have h2 : HasDerivAt (fun t : ℝ => -45 * Real.exp (-π * t)) _ y :=
          (h1.exp).const_mul (-45 : ℝ)
        exact h2.congr_deriv (by ring)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hg' hint_bd
      linarith
    rw [hval] at hni
    have hlt := exp_neg_pi_mul_lt_quarter_of_half_le (le_refl (1 / 2 : ℝ))
    linarith [Real.exp_pos (-π * z0.im)]
  have htri := norm_add_le (g z0 - g zbase) (g zbase)
  simp only [sub_add_cancel] at htri
  linarith

/-! ### Section 4: `SL(2, ℤ)`-orbit separation `jInv_eq_iff` and `K2_eq_imp_orbit` -/

private lemma exists_disjoint_sl2z_nhds {z₁ z₂ : ℍ} (h : ∀ γ : SL(2, ℤ), z₁ ≠ γ • z₂) :
    ∃ V₁ V₂ : Set ℍ, IsOpen V₁ ∧ IsOpen V₂ ∧ z₁ ∈ V₁ ∧ z₂ ∈ V₂ ∧
      ∀ a ∈ V₁, ∀ b ∈ V₂, ∀ γ : SL(2, ℤ), a ≠ γ • b := by
  let := MulAction.orbitRel 𝒮ℒ ℍ
  let q : ℍ → Quotient (MulAction.orbitRel 𝒮ℒ ℍ) := Quotient.mk'
  have hq_ne : q z₁ ≠ q z₂ := by
    intro heq
    have hrel : MulAction.orbitRel 𝒮ℒ ℍ z₁ z₂ := Quotient.exact heq
    obtain ⟨⟨g, ⟨γ, rfl⟩⟩, hgz⟩ := hrel
    exact h γ hgz.symm
  obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hdisj⟩ := t2_separation hq_ne
  refine ⟨q ⁻¹' U₁, q ⁻¹' U₂, hU₁.preimage continuous_quot_mk, hU₂.preimage continuous_quot_mk,
    hz₁, hz₂, fun a ha b hb γ hab => ?_⟩
  have hqa : q a = q b := by
    apply Quotient.sound
    refine ⟨⟨(γ : GL (Fin 2) ℝ), ⟨γ, rfl⟩⟩, ?_⟩
    exact hab.symm
  exact Set.disjoint_left.mp hdisj ha (hqa ▸ hb)

/-- **Orbit separation for the modular `j`-invariant:** `j(z₁) = j(z₂)` if and only if
`z₁` and `z₂` lie in the same `SL(2, ℤ)`-orbit. -/
theorem jInv_eq_iff (z₁ z₂ : ℍ) : jInv z₁ = jInv z₂ ↔ ∃ γ : SL(2, ℤ), z₁ = γ • z₂ := by
  constructor
  swap
  · rintro ⟨γ, rfl⟩; exact jInv_smul γ z₂
  -- Define the set `B_all` of values with two inequivalent preimages
  let B_all : Set ℂ := {w : ℂ | ∃ a b : ℍ, jInv a = w ∧ jInv b = w ∧ ∀ γ : SL(2, ℤ), a ≠ γ • b}
  let U : Set ℂ := ({(0 : ℂ), (1728 : ℂ)})ᶜ
  -- Step 1: `B_all` is open in `ℂ` (by proper discontinuity + Open Mapping Theorem)
  have hB_open : IsOpen B_all := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨a, b, ha, hb, hne⟩
    obtain ⟨V₁, V₂, hV₁, hV₂, haV₁, hbV₂, hdisj⟩ := exists_disjoint_sl2z_nhds hne
    have hmap_open : ∀ (z : ℍ) (V : Set ℍ), IsOpen V → z ∈ V → jInv '' V ∈ 𝓝 (jInv z) := by
      intro z V hV hzV
      have hanal : AnalyticAt ℂ (jInv ∘ ofComplex) (z : ℂ) :=
        differentiableOn_jInv.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
      have hnot_const :
          ¬ (∀ᶠ u in 𝓝 (z : ℂ), (jInv ∘ ofComplex) u = (jInv ∘ ofComplex) (z : ℂ)) := by
        intro hconst
        have hconn : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
        have hanal_on : AnalyticOnNhd ℂ (fun u => (jInv ∘ ofComplex) u - jInv z)
            upperHalfPlaneSet :=
          (differentiableOn_jInv.sub (differentiableOn_const (jInv z))).analyticOnNhd
            isOpen_upperHalfPlaneSet
        have hev0 : (fun u => (jInv ∘ ofComplex) u - jInv z) =ᶠ[𝓝 (z : ℂ)] 0 := by
          filter_upwards [hconst] with u hu
          simpa [UpperHalfPlane.ofComplex_apply] using sub_eq_zero.mpr hu
        have hall : ∀ u ∈ upperHalfPlaneSet, jInv (ofComplex u) = jInv z := fun u hu =>
          sub_eq_zero.mp (hanal_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn z.im_pos
            hev0 hu)
        have hbd : ∀ y : ℍ, ‖jInv y‖ ≤ ‖jInv z‖ := fun y => by
          have := hall (y : ℂ) y.im_pos
          rw [UpperHalfPlane.ofComplex_apply] at this
          rw [this]
        have hgt := (tendsto_norm_jInv_atImInfty.eventually (eventually_gt_atTop ‖jInv z‖)).exists
        obtain ⟨y, hy⟩ := hgt
        linarith [hbd y]
      have hnhds : 𝓝 (jInv z) ≤ Filter.map (jInv ∘ ofComplex) (𝓝 (z : ℂ)) := by
        simpa [UpperHalfPlane.ofComplex_apply] using
          hanal.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot_const
      have hV_mem : (UpperHalfPlane.coe '' V) ∈ 𝓝 (z : ℂ) := by
        have hopen_c : IsOpen (UpperHalfPlane.coe '' V) :=
          UpperHalfPlane.isOpenEmbedding_coe.isOpenMap V hV
        exact hopen_c.mem_nhds ⟨z, hzV, rfl⟩
      have hsub : (jInv ∘ ofComplex) '' (UpperHalfPlane.coe '' V) ⊆ jInv '' V := by
        rintro _ ⟨_, ⟨y, hyV, rfl⟩, rfl⟩
        exact ⟨y, hyV, by simp⟩
      exact Filter.mem_of_superset (hnhds (Filter.image_mem_map hV_mem)) hsub
    have h1 : jInv '' V₁ ∈ 𝓝 w := ha ▸ hmap_open a V₁ hV₁ haV₁
    have h2 : jInv '' V₂ ∈ 𝓝 w := hb ▸ hmap_open b V₂ hV₂ hbV₂
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
    rintro u ⟨⟨a', ha', rfl⟩, ⟨b', hb', hb'eq⟩⟩
    exact ⟨a', b', rfl, hb'eq, hdisj a' ha' b' hb'⟩
  -- Step 2: `B_all ∩ U` is closed in `U` (by fundamental domain compactness + local injectivity)
  have hB_closed_in_U : IsClosed ((Subtype.val : U → ℂ) ⁻¹' B_all) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u ⟨w, hwU⟩ hu_mem hu_tendsto
    have hw0 : w ≠ 0 := fun h => hwU (by simp [h])
    have hw1728 : w ≠ 1728 := fun h => hwU (by simp [h])
    choose a b ha hb hne using fun n => hu_mem n
    choose g₁ hg₁ using fun n => ModularGroup.exists_smul_mem_fd (a n)
    choose g₂ hg₂ using fun n => ModularGroup.exists_smul_mem_fd (b n)
    let a' : ℕ → ℍ := fun n => g₁ n • a n
    let b' : ℕ → ℍ := fun n => g₂ n • b n
    have ha'_j : ∀ n, jInv (a' n) = (u n : ℂ) := fun n => by rw [jInv_smul, ha n]
    have hb'_j : ∀ n, jInv (b' n) = (u n : ℂ) := fun n => by rw [jInv_smul, hb n]
    have hne' : ∀ n (γ : SL(2, ℤ)), a' n ≠ γ • b' n := by
      intro n γ heq
      have h1 : a n = ((g₁ n)⁻¹ * γ * g₂ n) • b n := by
        calc a n = (g₁ n)⁻¹ • (g₁ n • a n) := by rw [inv_smul_smul]
          _ = (g₁ n)⁻¹ • (γ • (g₂ n • b n)) := by
            change (g₁ n)⁻¹ • a' n = (g₁ n)⁻¹ • (γ • b' n)
            rw [heq]
          _ = ((g₁ n)⁻¹ * γ * g₂ n) • b n := by rw [smul_smul, smul_smul]
      exact hne n ((g₁ n)⁻¹ * γ * g₂ n) h1
    -- `‖u n‖` is bounded, so `a' n, b' n` lie in a compact `truncatedFundamentalDomain Y`
    have hu_coe : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 w) :=
      continuous_subtype_val.continuousAt.tendsto.comp hu_tendsto
    obtain ⟨R₀, hR₀⟩ := hu_coe.norm.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hR₀
    obtain ⟨N, hN⟩ := hR₀
    let R : ℝ := max R₀ 0 + ∑ k ∈ Finset.range N, ‖(u k : ℂ)‖
    have hR : ∀ n, ‖(u n : ℂ)‖ ≤ R := fun n => by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖(u k : ℂ)‖ :=
        Finset.sum_nonneg fun k _ => norm_nonneg _
      by_cases hn : N ≤ n
      · linarith [hN n hn, le_max_left R₀ 0]
      · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_le hn)
        have hle : ‖(u n : ℂ)‖ ≤ ∑ k ∈ Finset.range N, ‖(u k : ℂ)‖ :=
          Finset.single_le_sum (f := fun k => ‖(u k : ℂ)‖) (fun k _ => norm_nonneg _) hmem
        linarith [le_max_right R₀ 0]
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ z : ℍ, Y < z.im → R < ‖jInv z‖ := by
      have hev := tendsto_norm_jInv_atImInfty.eventually (eventually_gt_atTop R)
      rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hev
      obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hev
      exact ⟨Y, fun z hz => hY z.im hz.le z rfl⟩
    have ha'_cpt : ∀ n, a' n ∈ ModularGroup.truncatedFundamentalDomain Y := fun n => by
      refine ⟨hg₁ n, ?_⟩
      by_contra hgt; push Not at hgt
      have h1 := hY (a' n) hgt
      rw [ha'_j n] at h1
      linarith [hR n]
    have hb'_cpt : ∀ n, b' n ∈ ModularGroup.truncatedFundamentalDomain Y := fun n => by
      refine ⟨hg₂ n, ?_⟩
      by_contra hgt; push Not at hgt
      have h1 := hY (b' n) hgt
      rw [hb'_j n] at h1
      linarith [hR n]
    have hK_cpt : IsCompact (ModularGroup.truncatedFundamentalDomain Y ×ˢ
        ModularGroup.truncatedFundamentalDomain Y) :=
      (ModularGroup.isCompact_truncatedFundamentalDomain Y).prod
        (ModularGroup.isCompact_truncatedFundamentalDomain Y)
    obtain ⟨⟨a₀, b₀⟩, _, φ, hφ_mono, hφ_lim⟩ :=
      hK_cpt.tendsto_subseq (x := fun n => (a' n, b' n)) (fun n => ⟨ha'_cpt n, hb'_cpt n⟩)
    have ha₀_lim : Tendsto (fun k => a' (φ k)) atTop (𝓝 a₀) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hb₀_lim : Tendsto (fun k => b' (φ k)) atTop (𝓝 b₀) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hj_cont : Continuous jInv := by
      have h : jInv = (jInv ∘ ofComplex) ∘ UpperHalfPlane.coe := by ext z; simp
      rw [h]
      exact differentiableOn_jInv.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
        fun z => z.im_pos
    have hja₀ : jInv a₀ = w :=
      tendsto_nhds_unique (hj_cont.continuousAt.tendsto.comp ha₀_lim)
        (by simpa [Function.comp_def, ha'_j] using hu_coe.comp hφ_mono.tendsto_atTop)
    have hjb₀ : jInv b₀ = w :=
      tendsto_nhds_unique (hj_cont.continuousAt.tendsto.comp hb₀_lim)
        (by simpa [Function.comp_def, hb'_j] using hu_coe.comp hφ_mono.tendsto_atTop)
    refine ⟨a₀, b₀, hja₀, hjb₀, fun γ hγ => ?_⟩
    -- If `a₀ = γ • b₀`, local injectivity of `jInv ∘ ofComplex` at `a₀` contradicts `hne'`
    have hderiv_ne : 2 * π * I * (-E₄ a₀ ^ 2 * E₆ a₀ / ModularForm.discriminant a₀) ≠ 0 := by
      have hE4 : E₄ a₀ ≠ 0 := by
        intro h0; apply hw0; rw [← hja₀]; simp [jInv, h0]
      have hE6 : E₆ a₀ ≠ 0 := by
        intro h0; apply hw1728
        have h := jInv_sub_1728 a₀
        rw [hja₀, h0, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h
        exact h
      refine mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ?_
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hE4)) hE6)
        (ModularForm.discriminant_ne_zero a₀)
    have hstrict : HasStrictDerivAt (jInv ∘ ofComplex)
        (2 * π * I * (-E₄ a₀ ^ 2 * E₆ a₀ / ModularForm.discriminant a₀)) (a₀ : ℂ) :=
      ((differentiableOn_jInv.analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds a₀.im_pos)).hasStrictDerivAt).congr_deriv
        (hasDerivAt_jInv a₀).deriv
    have hlinv := hstrict.eventually_left_inverse hderiv_ne
    have hγb_lim : Tendsto (fun k => ((γ • b' (φ k) : ℍ) : ℂ)) atTop (𝓝 (a₀ : ℂ)) := by
      rw [hγ]
      have hγ_cont : Continuous (fun z : ℍ => γ • z) :=
        continuous_const_smul (γ : GL (Fin 2) ℝ)
      exact UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp
        (hγ_cont.continuousAt.tendsto.comp hb₀_lim)
    have ha_coe_lim : Tendsto (fun k => ((a' (φ k) : ℍ) : ℂ)) atTop (𝓝 (a₀ : ℂ)) :=
      UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp ha₀_lim
    have hev1 := ha_coe_lim.eventually hlinv
    have hev2 := hγb_lim.eventually hlinv
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have heq_j : (jInv ∘ ofComplex) ((a' (φ k) : ℍ) : ℂ) =
        (jInv ∘ ofComplex) ((γ • b' (φ k) : ℍ) : ℂ) := by
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply, jInv_smul, ha'_j, hb'_j]
    have hcoe_eq : ((a' (φ k) : ℍ) : ℂ) = ((γ • b' (φ k) : ℍ) : ℂ) := by
      rw [← hk1, heq_j, hk2]
    exact hne' (φ k) γ (UpperHalfPlane.ext hcoe_eq)
  -- Step 3: Base point `w₀ ∈ U \ B_all` via `cuspFunction 1 Δ / cuspFunction 1 E₄ ^ 3` near `q = 0`
  have hex_not_mem : ∃ w₀ ∈ U, w₀ ∉ B_all := by
    let fΔ : ℂ → ℂ := cuspFunction 1 (CuspForm.discriminant : ℍ → ℂ)
    let fE : ℂ → ℂ := cuspFunction 1 (E₄ : ℍ → ℂ)
    let f : ℂ → ℂ := fun q => fΔ q / fE q ^ 3
    have hfΔ_anal : AnalyticAt ℂ fΔ 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL
    have hfE_anal : AnalyticAt ℂ fE 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
    have hfΔ_zero : fΔ 0 = 0 :=
      CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
    have hfE_zero : fE 0 = 1 := by
      have h0 := EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
      rw [qExpansion_coeff] at h0
      simpa [fE] using h0
    have hfΔ_deriv : deriv fΔ 0 = 1 := by
      have h1 := ModularForm.discriminant_qExpansion_coeff_one
      rw [qExpansion_coeff] at h1
      simpa [fΔ, iteratedDeriv_one] using h1
    have hf_anal : AnalyticAt ℂ f 0 :=
      hfΔ_anal.div (hfE_anal.pow 3) (by rw [hfE_zero]; norm_num)
    have hf_deriv : HasDerivAt f 1 0 := by
      have h1 : HasDerivAt fΔ 1 0 := hfΔ_deriv ▸ hfΔ_anal.differentiableAt.hasDerivAt
      have h2 := (hfE_anal.differentiableAt.hasDerivAt).pow 3
      have hdiv : HasDerivAt f _ 0 := h1.div h2 (by simp [hfE_zero])
      refine hdiv.congr_deriv ?_
      simp [hfΔ_zero, hfE_zero]
    have hf_strict : HasStrictDerivAt f 1 0 := hf_anal.hasStrictDerivAt.congr_deriv hf_deriv.deriv
    have hlinv := hf_strict.eventually_left_inverse one_ne_zero
    rw [Metric.eventually_nhds_iff] at hlinv
    obtain ⟨δ, hδ_pos, hδ⟩ := hlinv
    -- Choose `Y₀` large enough so `Im z ≥ Y₀ ⇒ ‖qParam 1 z‖ < δ`
    obtain ⟨Y₀, hY₀⟩ :
        ∃ Y₀ : ℝ, ∀ z : ℍ, Y₀ ≤ z.im → ‖Function.Periodic.qParam 1 (z : ℂ)‖ < δ := by
      have hev := (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).eventually
        (Metric.ball_mem_nhds (0 : ℂ) hδ_pos)
      rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hev
      obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hev
      exact ⟨Y₀, fun z hz => by
        simpa [Metric.mem_ball, dist_zero_right] using hY₀ z.im hz z rfl⟩
    -- Bound `‖jInv‖` on `truncatedFundamentalDomain Y₀`
    have hj_cont : Continuous jInv := by
      have h : jInv = (jInv ∘ ofComplex) ∘ UpperHalfPlane.coe := by ext z; simp
      rw [h]
      exact differentiableOn_jInv.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
        fun z => z.im_pos
    obtain ⟨M, hM⟩ :=
      (ModularGroup.isCompact_truncatedFundamentalDomain Y₀).exists_bound_of_continuousOn
        hj_cont.continuousOn
    obtain ⟨z₀, hz₀⟩ := (tendsto_norm_jInv_atImInfty.eventually
      (eventually_gt_atTop (max (max M 0) 1728))).exists
    refine ⟨jInv z₀, ?_, ?_⟩
    · intro hmem
      rcases hmem with h0 | h1728
      · rw [h0, norm_zero] at hz₀
        linarith [le_max_right (max M 0) 1728, lt_of_le_of_lt (le_max_right (max M 0) 1728) hz₀]
      · rw [h1728] at hz₀
        have : ‖(1728 : ℂ)‖ = 1728 := by norm_num
        rw [this] at hz₀
        linarith [le_max_right (max M 0) 1728]
    · rintro ⟨a, b, ha, hb, hne⟩
      obtain ⟨g₁, hg₁⟩ := ModularGroup.exists_smul_mem_fd a
      obtain ⟨g₂, hg₂⟩ := ModularGroup.exists_smul_mem_fd b
      set a' := g₁ • a
      set b' := g₂ • b
      have hja' : jInv a' = jInv z₀ := by rw [jInv_smul, ha]
      have hjb' : jInv b' = jInv z₀ := by rw [jInv_smul, hb]
      have ha'_im : Y₀ ≤ a'.im := by
        by_contra hlt; push Not at hlt
        have h1 := hM a' ⟨hg₁, hlt.le⟩
        rw [hja'] at h1
        linarith [le_max_left (max M 0) 1728, le_max_left M 0]
      have hb'_im : Y₀ ≤ b'.im := by
        by_contra hlt; push Not at hlt
        have h1 := hM b' ⟨hg₂, hlt.le⟩
        rw [hjb'] at h1
        linarith [le_max_left (max M 0) 1728, le_max_left M 0]
      have hf_eq : ∀ z : ℍ, f (Function.Periodic.qParam 1 (z : ℂ)) = (jInv z)⁻¹ := by
        intro z
        have h1 : fΔ (Function.Periodic.qParam 1 (z : ℂ)) = ModularForm.discriminant z :=
          SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant z
            one_mem_strictPeriods_SL one_ne_zero
        have h2 : fE (Function.Periodic.qParam 1 (z : ℂ)) = E₄ z :=
          SlashInvariantFormClass.eq_cuspFunction E₄ z
            one_mem_strictPeriods_SL one_ne_zero
        simp only [f, h1, h2, jInv, inv_div]
      have hqa := hδ (by simpa [dist_zero_right] using hY₀ a' ha'_im)
      have hqb := hδ (by simpa [dist_zero_right] using hY₀ b' hb'_im)
      have hq_eq : Function.Periodic.qParam 1 (a' : ℂ) = Function.Periodic.qParam 1 (b' : ℂ) := by
        rw [← hqa, hf_eq a', hja', ← hjb', ← hf_eq b', hqb]
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one] at hq_eq
      rw [Complex.exp_eq_exp_iff_exists_int] at hq_eq
      obtain ⟨m, hm⟩ := hq_eq
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hsub : (a' : ℂ) = (m : ℂ) + (b' : ℂ) := by
        apply mul_left_cancel₀ h2pi
        linear_combination hm
      have hT : a' = ModularGroup.T ^ m • b' := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, hsub]
        simp
      have horb : a = (g₁⁻¹ * (ModularGroup.T ^ m * g₂)) • b := by
        calc a = g₁⁻¹ • a' := by simp [a']
          _ = g₁⁻¹ • (ModularGroup.T ^ m • (g₂ • b)) := by rw [hT]
          _ = (g₁⁻¹ * (ModularGroup.T ^ m * g₂)) • b := by rw [smul_smul, smul_smul, mul_assoc]
      exact hne _ horb
  -- Step 4: `U` is connected and dense, so `B_all ∩ U = ∅`, hence `B_all = ∅`
  have hU_conn : IsConnected U := by
    refine Set.Countable.isConnected_compl_of_one_lt_rank ?_ (Set.to_countable _)
    simp
  have hBU_empty : B_all ∩ U = ∅ := by
    have hclopen : IsClopen ((Subtype.val : U → ℂ) ⁻¹' B_all) :=
      ⟨hB_closed_in_U, hB_open.preimage continuous_subtype_val⟩
    have : ConnectedSpace U := Subtype.connectedSpace hU_conn
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · ext w; constructor
      · rintro ⟨hwB, hwU⟩
        have : (⟨w, hwU⟩ : U) ∈ (∅ : Set U) := hemp ▸ hwB
        exact this.elim
      · exact False.elim
    · obtain ⟨w₀, hw₀U, hw₀B⟩ := hex_not_mem
      have : (⟨w₀, hw₀U⟩ : U) ∈ (Subtype.val : U → ℂ) ⁻¹' B_all := by rw [huniv]; trivial
      exact (hw₀B this).elim
  have hU_dense : Dense U := by
    rw [dense_iff_inter_open]
    intro V hV hVne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : V ⊆ {(0 : ℂ), (1728 : ℂ)} := fun w hw => by
      by_contra hnot
      have : w ∈ V ∩ U := ⟨hw, hnot⟩
      rw [hemp] at this; exact this
    obtain ⟨v, hv⟩ := hVne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV v hv
    have hinf : (Metric.ball v r).Infinite := by
      refine Set.Infinite.mono
        (s := Set.image (fun n : ℕ => v + ((r / (n + 2 : ℝ) : ℝ) : ℂ)) Set.univ)
        ?_ (Set.infinite_univ.image ?_)
      · rintro _ ⟨n, _, rfl⟩
        rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_lt_self hr_pos hn
      · intro m _ n _ heq
        have h1 := congrArg Complex.re heq
        simp only [Complex.add_re, Complex.ofReal_re, add_right_inj] at h1
        have h2 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
          have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
          have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hr_pos.ne'] at h1
          linarith
        exact_mod_cast (by linarith : (m : ℝ) = n)
    exact hinf ((Set.toFinite {(0 : ℂ), (1728 : ℂ)}).subset (hr_sub.trans hsub))
  have hB_empty : B_all = ∅ := by
    by_contra hne
    obtain ⟨w, hwB, hwU⟩ := hU_dense.inter_open_nonempty B_all hB_open
      (Set.nonempty_iff_ne_empty.mpr hne)
    have : w ∈ B_all ∩ U := ⟨hwB, hwU⟩
    rw [hBU_empty] at this; exact this
  intro hEq
  by_contra hnot
  have hmem : jInv z₁ ∈ B_all := ⟨z₁, z₂, rfl, hEq.symm, fun γ hγ => hnot ⟨γ, hγ⟩⟩
  rw [hB_empty] at hmem; exact hmem

/-- `K₂(z₁) = K₂(z₂)` implies `z₁` and `z₂` lie in the same `SL(2, ℤ)`-orbit. -/
theorem K2_eq_imp_orbit {z₁ z₂ : ℍ} (h : K2 z₁ = K2 z₂) :
    ∃ γ : SL(2, ℤ), z₁ = γ • z₂ := by
  have hj : jInv z₁ = jInv z₂ := by rw [jInv_eq_K2, jInv_eq_K2, h]
  exact (jInv_eq_iff z₁ z₂).mp hj

/-- `E₆(i) = 0`. -/
theorem E₆_I : E₆ UpperHalfPlane.I = 0 := by
  have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext; rw [UpperHalfPlane.modular_S_smul]; simp
  have h := E₆_S_smul UpperHalfPlane.I
  rw [hSI] at h
  have hI6 : (UpperHalfPlane.I : ℂ) ^ 6 = -1 := by
    change I ^ 6 = -1
    have : I ^ 6 = (I ^ 2) ^ 3 := by ring
    rw [this, Complex.I_sq]; norm_num
  rw [hI6] at h
  linear_combination h / 2

/-- `E₄(ρ) = 0` where `ρ = -1/2 + i √3 / 2`. -/
theorem E₄_rho : E₄ (⟨-1 / 2 + (Real.sqrt 3 / 2) * I, by simp⟩ : ℍ) = 0 := by
  let ρ : ℍ := ⟨-1 / 2 + (Real.sqrt 3 / 2) * I, by simp⟩
  have hρ_sq : (ρ : ℂ) ^ 2 + (ρ : ℂ) + 1 = 0 := by
    have hcoe : (ρ : ℂ) = -1 / 2 + ((Real.sqrt 3 : ℂ) / 2) * I := rfl
    rw [hcoe]
    have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 4 : ℂ) * (Real.sqrt 3 : ℂ) ^ 2 * hI2 + (-1 / 4 : ℂ) * hsq
  have hρ_ne : (ρ : ℂ) ≠ 0 := ρ.ne_zero
  have hTS : (1 : ℝ) +ᵥ ρ = ModularGroup.S • ρ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.modular_S_smul]
    change (1 : ℂ) + (ρ : ℂ) = (-(ρ : ℂ))⁻¹
    field_simp
    linear_combination hρ_sq
  have h4 : E₄ ρ = (ρ : ℂ) ^ 4 * E₄ ρ := by
    calc E₄ ρ = E₄ ((1 : ℝ) +ᵥ ρ) := (E₄_vadd_one ρ).symm
      _ = E₄ (ModularGroup.S • ρ) := by rw [hTS]
      _ = (ρ : ℂ) ^ 4 * E₄ ρ := E₄_S_smul ρ
  have hρ4 : (ρ : ℂ) ^ 4 - 1 ≠ 0 := by
    have hρ3 : (ρ : ℂ) ^ 3 = 1 := by linear_combination ((ρ : ℂ) - 1) * hρ_sq
    have heq : (ρ : ℂ) ^ 4 - 1 = (ρ : ℂ) - 1 := by linear_combination (ρ : ℂ) * hρ3
    rw [heq]
    intro h1
    have him := congrArg Complex.im h1
    simp [ρ] at him
  have hmul : ((ρ : ℂ) ^ 4 - 1) * E₄ ρ = 0 := by linear_combination -h4
  exact (mul_eq_zero.mp hmul).resolve_left hρ4

/-- `E₄(z) ≠ 0` whenever `Im z > 1`. -/
theorem E₄_ne_zero_of_im_gt_one {z : ℍ} (hz : 1 < z.im) : E₄ z ≠ 0 := by
  intro h0
  let ρ : ℍ := ⟨-1 / 2 + (Real.sqrt 3 / 2) * I, by simp⟩
  have hE4ρ : E₄ ρ = 0 := E₄_rho
  have hj : jInv z = jInv ρ := by simp [jInv, h0, hE4ρ]
  obtain ⟨γ, rfl⟩ := (jInv_eq_iff z ρ).mp hj
  obtain ⟨_, _, him⟩ := sl2z_re_im_eq γ ρ
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h; push Not at h
    have hdet := γ.2
    rw [Matrix.det_fin_two] at hdet
    simp only [c, d] at h
    rw [h.1, h.2] at hdet; norm_num at hdet
  have hquad : (1 : ℝ) ≤ (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 := by
    have hint : (1 : ℤ) ≤ c ^ 2 - c * d + d ^ 2 := by
      have hpos : 0 < 4 * (c ^ 2 - c * d + d ^ 2) := by
        have : 4 * (c ^ 2 - c * d + d ^ 2) = (2 * c - d) ^ 2 + 3 * d ^ 2 := by ring
        rw [this]
        rcases hcd with hc | hd
        · rcases eq_or_ne d 0 with hd0 | hd
          · rw [hd0]; have h2c : (0 : ℤ) < (2 * c) ^ 2 := sq_pos_of_ne_zero (by omega); linarith
          · positivity
        · positivity
      omega
    exact_mod_cast hint
  have hden : (c * ρ.re + d) ^ 2 + (c * ρ.im) ^ 2 =
      (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 := by
    have hre : ρ.re = -1 / 2 := by simp [ρ]
    have him' : ρ.im = Real.sqrt 3 / 2 := by simp [ρ]
    rw [hre, him']; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hρim : ρ.im < 1 := by
    have : ρ.im = Real.sqrt 3 / 2 := by simp [ρ]
    rw [this]
    have : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hle : (γ • ρ).im ≤ ρ.im := by
    rw [him, hden]
    exact div_le_self ρ.im_pos.le hquad
  linarith

/-- `E₆(z) ≠ 0` whenever `Im z > 1`. -/
theorem E₆_ne_zero_of_im_gt_one {z : ℍ} (hz : 1 < z.im) : E₆ z ≠ 0 := by
  intro h0
  have hj : jInv z = jInv UpperHalfPlane.I := by
    have h1 := jInv_sub_1728 z
    have h2 := jInv_sub_1728 UpperHalfPlane.I
    rw [h0, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h1
    rw [E₆_I, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h2
    rw [h1, h2]
  obtain ⟨γ, rfl⟩ := (jInv_eq_iff z UpperHalfPlane.I).mp hj
  have hle := sl2z_im_le_max γ UpperHalfPlane.I
  have hIim : UpperHalfPlane.I.im = 1 := rfl
  rw [hIim, div_one, max_self] at hle
  linarith

/-- `E₄(z) ≠ 0` on `{|Re z| ≤ 2/25, Im z ≥ 7/10}`. -/
theorem E₄_ne_zero_of_strip {z : ℍ} (hre : |z.re| ≤ 2 / 25) (him : 7 / 10 ≤ z.im) :
    E₄ z ≠ 0 := by
  intro h0
  let ρ : ℍ := ⟨-1 / 2 + (Real.sqrt 3 / 2) * I, by simp⟩
  have hE4ρ : E₄ ρ = 0 := E₄_rho
  have hj : jInv z = jInv ρ := by simp [jInv, h0, hE4ρ]
  obtain ⟨γ, rfl⟩ := (jInv_eq_iff z ρ).mp hj
  obtain ⟨_, hγre, hγim⟩ := sl2z_re_im_eq γ ρ
  set a : ℤ := γ 0 0; set b : ℤ := γ 0 1; set c : ℤ := γ 1 0; set d : ℤ := γ 1 1
  have hdet : a * d - b * c = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  have hreρ : ρ.re = -1 / 2 := by simp [ρ]
  have himρ : ρ.im = Real.sqrt 3 / 2 := by simp [ρ]
  have hden : (c * ρ.re + d) ^ 2 + (c * ρ.im) ^ 2 =
      (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 := by
    rw [hreρ, himρ]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2] at hdet; norm_num at hdet
  have hge1 : (1 : ℤ) ≤ c ^ 2 - c * d + d ^ 2 := by
    have hpos : 0 < 4 * (c ^ 2 - c * d + d ^ 2) := by
      have : 4 * (c ^ 2 - c * d + d ^ 2) = (2 * c - d) ^ 2 + 3 * d ^ 2 := by ring
      rw [this]
      rcases hcd with hc | hd
      · rcases eq_or_ne d 0 with hd0 | hd
        · rw [hd0]; have h2c : (0 : ℤ) < (2 * c) ^ 2 := sq_pos_of_ne_zero (by omega); linarith
        · positivity
      · positivity
    omega
  -- If `c² - cd + d² ≥ 2`, then `Im(γ • ρ) ≤ √3 / 4 < 7/10`; otherwise `c² - cd + d² = 1`
  have hquad_int : c ^ 2 - c * d + d ^ 2 = 1 := by
    have hlt2 : (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 < 2 := by
      by_contra hge; push Not at hge
      have hsq3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h1 : (γ • ρ).im ≤ Real.sqrt 3 / 4 := by
        rw [hγim, hden, himρ]
        calc Real.sqrt 3 / 2 / ((c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2)
            ≤ Real.sqrt 3 / 2 / 2 := by gcongr
          _ = Real.sqrt 3 / 4 := by ring
      linarith
    have hlt2_int : c ^ 2 - c * d + d ^ 2 < 2 := by
      have : ((c ^ 2 - c * d + d ^ 2 : ℤ) : ℝ) < (2 : ℤ) := by push_cast; exact hlt2
      exact_mod_cast this
    omega
  -- With `c² - cd + d² = 1`, `2 * Re(γ • ρ)` is an odd integer, contradicting `|Re| ≤ 2/25`!
  have hre2 : 2 * (γ • ρ).re = ((2 * a * c + 2 * b * d - a * d - b * c : ℤ) : ℝ) := by
    rw [hγre, hden]
    have hq1 : (c : ℝ) ^ 2 - (c : ℝ) * (d : ℝ) + (d : ℝ) ^ 2 = 1 := by exact_mod_cast hquad_int
    rw [hq1, div_one, hreρ, himρ]
    push_cast; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hodd : (2 * a * c + 2 * b * d - a * d - b * c) ≠ 0 := by
    intro h0
    have h2 : 2 * (a * c + b * d - b * c) = 1 := by linear_combination h0 + hdet
    omega
  have habs1 : (1 : ℝ) ≤ |((2 * a * c + 2 * b * d - a * d - b * c : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hodd
  rw [← hre2, abs_mul, abs_of_pos two_pos] at habs1
  linarith

/-- `E₆(z) ≠ 0` on `{|Re z| ≤ 2/25, Im z ≥ 7/10, z ≠ I}`. -/
theorem E₆_ne_zero_of_strip_ne_I {z : ℍ} (hre : |z.re| ≤ 2 / 25) (him : 7 / 10 ≤ z.im)
    (hne : z ≠ UpperHalfPlane.I) : E₆ z ≠ 0 := by
  intro h0
  have hj : jInv z = jInv UpperHalfPlane.I := by
    have h1 := jInv_sub_1728 z
    have h2 := jInv_sub_1728 UpperHalfPlane.I
    rw [h0, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h1
    rw [E₆_I, zero_pow two_ne_zero, zero_div, sub_eq_zero] at h2
    rw [h1, h2]
  obtain ⟨γ, rfl⟩ := (jInv_eq_iff z UpperHalfPlane.I).mp hj
  obtain ⟨hden_pos, hγre, hγim⟩ := sl2z_re_im_eq γ UpperHalfPlane.I
  set a : ℤ := γ 0 0; set b : ℤ := γ 0 1; set c : ℤ := γ 1 0; set d : ℤ := γ 1 1
  have hI_re : UpperHalfPlane.I.re = 0 := rfl
  have hI_im : UpperHalfPlane.I.im = 1 := rfl
  rw [hI_re, hI_im] at hden_pos hγre hγim
  have hden : (c * (0 : ℝ) + d) ^ 2 + (c * 1) ^ 2 = (c : ℝ) ^ 2 + (d : ℝ) ^ 2 := by ring
  rw [hden] at hden_pos hγre hγim
  have hcd1 : c ^ 2 + d ^ 2 = 1 := by
    have hlt2 : (c : ℝ) ^ 2 + (d : ℝ) ^ 2 < 2 := by
      by_contra hge; push Not at hge
      have h1 : (γ • UpperHalfPlane.I).im ≤ 1 / 2 := by
        rw [hγim]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hge
      linarith
    have hge1 : (1 : ℤ) ≤ c ^ 2 + d ^ 2 := by
      have : (0 : ℝ) < ((c ^ 2 + d ^ 2 : ℤ) : ℝ) := by push_cast; exact hden_pos
      have : (0 : ℤ) < c ^ 2 + d ^ 2 := by exact_mod_cast this
      omega
    have hlt2_int : c ^ 2 + d ^ 2 < 2 := by
      have : ((c ^ 2 + d ^ 2 : ℤ) : ℝ) < (2 : ℤ) := by push_cast; exact hlt2
      exact_mod_cast this
    omega
  have hcd_one : (c : ℝ) ^ 2 + (d : ℝ) ^ 2 = 1 := by exact_mod_cast hcd1
  have him1 : (γ • UpperHalfPlane.I).im = 1 := by rw [hγim, hcd_one, div_one]
  have hre_int : (γ • UpperHalfPlane.I).re = ((a * c + b * d : ℤ) : ℝ) := by
    rw [hγre, hcd_one, div_one]; push_cast; ring
  have hab_zero : a * c + b * d = 0 := by
    by_contra hnz
    have h1 : (1 : ℝ) ≤ |((a * c + b * d : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
    rw [← hre_int] at h1; linarith
  have hre0 : (γ • UpperHalfPlane.I).re = 0 := by rw [hre_int, hab_zero]; simp
  exact hne (UpperHalfPlane.ext (Complex.ext hre0 him1))

end

end MathlibExt.Analysis.Fourier.CKMRVModularTools
