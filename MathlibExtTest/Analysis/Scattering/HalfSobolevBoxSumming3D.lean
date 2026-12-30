/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D

/-!
# Tests for `HalfSobolevBoxSumming3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D
open MeasureTheory Real

public section

namespace HalfSobolevBoxSumming3DTest

/-! ## A two-piece witness: `χ₀ = cos x₀`, `χ₁ = sin x₀` -/

/-- The first coordinate. -/
noncomputable abbrev P : E3 →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- `χ₀ = cos x₀`, `χ₁ = sin x₀`, so `χ₀² + χ₁² = 1` everywhere. -/
noncomputable def χ (j : Fin 2) (x : E3) : ℝ := if j = 0 then Real.cos (P x) else Real.sin (P x)

/-- `Dχ₀ = -sin x₀ · dx₀`, `Dχ₁ = cos x₀ · dx₀`. -/
noncomputable def χ' (j : Fin 2) (x : E3) : E3 →L[ℝ] ℝ :=
  if j = 0 then (-Real.sin (P x)) • P else Real.cos (P x) • P

theorem χ_zero : χ 0 = fun x => Real.cos (P x) := by funext x; simp [χ]

theorem χ_one : χ 1 = fun x => Real.sin (P x) := by funext x; simp [χ]

theorem χ'_zero (x : E3) : χ' 0 x = (-Real.sin (P x)) • P := by simp [χ']

theorem χ'_one (x : E3) : χ' 1 x = Real.cos (P x) • P := by simp [χ']

theorem hasFDerivAt_χ (j : Fin 2) (x : E3) : HasFDerivAt (χ j) (χ' j x) x := by
  fin_cases j
  · have h := (Real.hasDerivAt_cos (P x)).comp_hasFDerivAt x P.hasFDerivAt
    rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, χ_zero, χ'_zero]
    exact h
  · have h := (Real.hasDerivAt_sin (P x)).comp_hasFDerivAt x P.hasFDerivAt
    rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, χ_one, χ'_one]
    exact h

theorem continuous_χ (j : Fin 2) : Continuous (χ j) := by
  fin_cases j
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, χ_zero]
    exact Real.continuous_cos.comp P.continuous
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, χ_one]
    exact Real.continuous_sin.comp P.continuous

theorem continuous_χ' (j : Fin 2) (v : E3) : Continuous fun x => χ' j x v := by
  fin_cases j
  · simp only [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, χ'_zero,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ((Real.continuous_sin.comp P.continuous).neg).mul continuous_const
  · simp only [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, χ'_one,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact (Real.continuous_cos.comp P.continuous).mul continuous_const

theorem sum_χ_sq (x : E3) : ∑ j, χ j x ^ 2 = 1 := by
  simp [Fin.sum_univ_two, χ_zero, χ_one, Real.cos_sq_add_sin_sq]

theorem norm_P_le : ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, Real.norm_eq_abs]
  have h := EuclideanSpace.norm_sq_eq x
  have h0 : ‖x 0‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  have : P x ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h]; simpa [P] using h0
  exact abs_le_of_sq_le_sq this (norm_nonneg _)

theorem sum_norm_χ'_sq (x : E3) : ∑ j, ‖χ' j x‖ ^ 2 ≤ 1 ^ 2 := by
  simp only [Fin.sum_univ_two, χ'_zero, χ'_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    abs_neg]
  have hP := norm_P_le
  have hP2 : ‖P‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg P]
  nlinarith [Real.sin_sq_add_cos_sq (P x), sq_nonneg (Real.sin (P x)),
    sq_nonneg (Real.cos (P x))]

theorem sum_χ_sub_sq (x y : E3) : ∑ j, (χ j x - χ j y) ^ 2 ≤ 1 ^ 2 * ‖x - y‖ ^ 2 := by
  simp only [Fin.sum_univ_two, χ_zero, χ_one, one_pow, one_mul]
  have hc := Real.one_sub_sq_div_two_le_cos (x := P x - P y)
  rw [Real.cos_sub] at hc
  have hxy : |P x - P y| ≤ ‖x - y‖ := by
    rw [← map_sub]
    simpa [Real.norm_eq_abs] using (P.le_opNorm (x - y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_P_le)
  have hsq : (P x - P y) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
  nlinarith [Real.cos_sq_add_sin_sq (P x), Real.cos_sq_add_sin_sq (P y)]

/-- **Non-vacuous control**: the cosine/sine pair satisfies every hypothesis of the headline,
with `G = L = 1`, so `HalfSobolevSumming` holds with `Cov = (1 + 1 / (2√λ))²`. -/
theorem summing_cos_sin {lam : ℝ} (hlam : 0 < lam) :
    HalfSobolevSumming χ lam (sumConst lam 1 1) :=
  halfSobolevSumming_of hasFDerivAt_χ (fun j => (continuous_χ j).measurable)
    (fun j v => (continuous_χ' j v).measurable) zero_le_one zero_le_one sum_χ_sub_sq
    sum_norm_χ'_sq hlam fun x => (sum_χ_sq x).le

/-- **Non-vacuous control, `L²` version**: the same pair and constant for `L²` data. -/
theorem summing_cos_sin_L2 {lam : ℝ} (hlam : 0 < lam) :
    HalfSobolevSummingL2 χ lam (sumConst lam 1 1) :=
  halfSobolevSummingL2_of hasFDerivAt_χ (fun j => (continuous_χ j).measurable)
    (fun j v => (continuous_χ' j v).measurable) zero_le_one zero_le_one sum_χ_sub_sq
    sum_norm_χ'_sq hlam fun x => (sum_χ_sq x).le

/-- At `λ = 1` the constant is `9/4`. -/
example : sumConst 1 1 1 = 9 / 4 := by
  norm_num [sumConst]

end HalfSobolevBoxSumming3DTest

end

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.halfSobolevSumming_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSobolevSumming_of

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.negNorm_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negNorm_le_sum

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.integral_div_halfWeight_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_div_halfWeight_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.loc_pt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loc_pt

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.re_pair_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms re_pair_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.integral_energy_res' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_energy_res

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.inv_halfWeight_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv_halfWeight_eq

/-- info: 'HalfSobolevBoxSumming3DTest.summing_cos_sin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HalfSobolevBoxSumming3DTest.summing_cos_sin

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.halfSobolevSummingL2_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms halfSobolevSummingL2_of

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.negNormL2_le_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negNormL2_le_sum

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.re_inner_le_L2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms re_inner_le_L2

/-- info: 'MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D.negNormL2_toLp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negNormL2_toLp

/-- info: 'HalfSobolevBoxSumming3DTest.summing_cos_sin_L2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HalfSobolevBoxSumming3DTest.summing_cos_sin_L2
