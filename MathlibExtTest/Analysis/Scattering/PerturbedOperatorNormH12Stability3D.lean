/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D`
-/

open MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory
open scoped ComplexInnerProductSpace

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.inner_iterate_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_iterate_symm

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.norm_iterate_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iterate_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.norm_pow_two_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pow_two_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.le_of_forall_pow_two_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_of_forall_pow_two_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.norm_PRP_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_PRP_le

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.trunc_halfSobolev_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trunc_halfSobolev_bound

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.halfSobolev_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSobolev_bound

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.halfSobolev_bound_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms halfSobolev_bound_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.integral_fourier_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fourier_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.fourier_toLp_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_toLp_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.RemainderBound.halfSobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms RemainderBound.halfSobolev

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.launchOp_perturbed_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchOp_perturbed_stability

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.launchOp_perturbed_sup_C6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchOp_perturbed_sup_C6

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.nsq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nsq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.integrable_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_nsq

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.abs_smoothMul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_smoothMul_le

/--
info: 'MathlibExt.Analysis.Scattering.PerturbedOperatorNormH12Stability3D.remainderBound_smoothMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remainderBound_smoothMul

/-! ## The exponent on the data is above `1/2` -/

example : (1 / 2 : ℝ) < 8 / 13 := by norm_num

/-! ## The abstract lemma with `P = id` is the hypothesis itself -/

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R R' : H →ₗ[ℂ] H)
    (hRR : ∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) {ε : ℝ} (hε : 0 ≤ ε) (hR : ∀ u, ‖R u‖ ≤ ε * ‖u‖)
    (hR' : ∀ u, ‖R' u‖ ≤ ε * ‖u‖) (g : H) : ‖R g‖ ≤ ε * ‖g‖ := by
  simpa using norm_PRP_le LinearMap.id R R' (fun _ _ => rfl) hRR (c := 1) (B := 1) zero_le_one hε
    (fun u => by simp) (fun u => by simp) (by simpa using hR) (by simpa using hR') g

/-! ## The remainder hypothesis is satisfiable: `R = 0` -/

example : RemainderBound (0 : Lp (α := E3) ℂ 2 →ₗ[ℂ] Lp (α := E3) ℂ 2) 0 0 := by
  have hz : ∀ u : Lp (α := E3) ℂ 2,
      ((fourierOf 0 u : Lp (α := E3) ℂ 2) : E3 → ℂ) =ᵐ[volume] 0 := fun u => by
    simp only [fourierOf, LinearMap.zero_apply, map_zero]
    exact Lp.coeFn_zero _ _ _
  have hi : ∀ u, WInt halfW (fourierOf 0 u) := fun u =>
    (integrable_zero _ _ _).congr ((hz u).mono fun ξ h => by simp [h])
  have hb : ∀ u, wSq halfW (fourierOf 0 u) ≤ (0 * ‖u‖) ^ 2 := fun u => by
    rw [wSq, integral_congr_ae ((hz u).mono fun ξ h => by simp [h] : _ =ᵐ[volume] fun _ => (0 : ℝ))]
    simp
  exact ⟨fun _ _ => by simp, le_rfl, hi, hb, hi, hb⟩

/-! ## A nonzero instance: `R = 𝓕⁻¹ jw^{-1/2} 𝓕` (order `−1`) with `ε = 1` -/

example : RemainderBound (fmul (measurable_smoothMul 1) (abs_smoothMul_le zero_le_one))
    (fmul (measurable_smoothMul 1) (abs_smoothMul_le zero_le_one)) 1 :=
  remainderBound_smoothMul zero_le_one

/-- It feeds the `H^{-1/2} → H^{1/2}` bound with constant `1`. -/
example (f : Lp (α := E3) ℂ 2) :
    ∫ ξ, halfW ξ * nsq (Lp.fourierTransformₗᵢ E3 ℂ
        (fmul (measurable_smoothMul 1) (abs_smoothMul_le zero_le_one) f)) ξ ≤
      1 ^ 2 * ∫ ξ, nsq (Lp.fourierTransformₗᵢ E3 ℂ f) ξ / halfW ξ :=
  ((remainderBound_smoothMul zero_le_one).halfSobolev f).2
