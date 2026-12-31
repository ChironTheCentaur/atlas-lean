/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D`
-/

open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.norm_mulOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mulOp_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.continuous_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.toLp_smulLeft_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toLp_smulLeft_eq

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.norm_inner_self_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_self_L2

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.norm_inner_mulOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_mulOp_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.integral_cutoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cutoff_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.bumpN_temperate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpN_temperate

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.abs_bumpN_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_bumpN_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.abs_inner_bumpN_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_bumpN_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.bumpN_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpN_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.integral_inner_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inner_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.fourier_side_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_side_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.sum_inner_ej_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_inner_ej_sq

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.wSq_le_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wSq_le_aux

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.wSq_le_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wSq_le_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.weak_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_extend

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.trunc_bound_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trunc_bound_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.norm_inner_le_halfSobolev_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfSobolev_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.two_pi_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_pi_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.inner_smulLeft_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_smulLeft_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D.weak_bound_fmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_bound_fmul

/-! ### Controls -/

section Controls

theorem abs_inv_halfWeight_le {lam : ℝ} (hlam : 0 < lam) (ξ : E3) :
    |(halfWeight lam ξ)⁻¹| ≤ (√lam)⁻¹ := by
  have h0 : 0 < √lam := Real.sqrt_pos.2 hlam
  rw [abs_of_pos (inv_pos.2 (h0.trans_le (sqrt_le_halfWeight ξ)))]
  exact inv_anti₀ h0 (sqrt_le_halfWeight ξ)

theorem pi_norm_le_halfWeight {lam : ℝ} (hlam : 0 ≤ lam) (ξ : E3) :
    π * ‖ξ‖ ≤ halfWeight lam ξ := by
  rw [halfWeight, ← Real.sqrt_sq (by positivity : 0 ≤ π * ‖ξ‖)]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem abs_inner_ej_inv_halfWeight_le {lam : ℝ} (hlam : 0 < lam) (j : Fin 3) (ξ : E3) :
    |inner ℝ ξ (ej j) * (halfWeight lam ξ)⁻¹| ≤ π⁻¹ := by
  have hw : 0 < halfWeight lam ξ := (Real.sqrt_pos.2 hlam).trans_le (sqrt_le_halfWeight ξ)
  have h1 : |inner ℝ ξ (ej j)| ≤ ‖ξ‖ := by
    simpa [ej] using abs_real_inner_le_norm ξ (ej j)
  rw [abs_mul, abs_of_pos (inv_pos.2 hw), ← div_eq_mul_inv, div_le_iff₀ hw]
  have h2 := pi_norm_le_halfWeight hlam.le ξ
  have hπ := pi_pos
  calc |inner ℝ ξ (ej j)| ≤ ‖ξ‖ := h1
    _ = π⁻¹ * (π * ‖ξ‖) := by field_simp
    _ ≤ π⁻¹ * halfWeight lam ξ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Non-vacuity of the headline: `R = Λ⁻¹ = 𝓕⁻¹ w⁻¹ 𝓕` with `w = √(λ + π²|ξ|²)` meets every
hypothesis, with `C₀ = λ^{-1/2}` (`norm_fmul_le`) and `C₁ = 2π · π⁻¹ = 2` (`weak_bound_fmul`). -/
example {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, ℂ)) :
    ‖⟪fmul (measurable_halfWeight lam).inv (abs_inv_halfWeight_le hlam) (f.toLp 2), f.toLp 2⟫‖ ≤
      √(lam * ((√lam)⁻¹) ^ 2 + 3 * (2 * π * π⁻¹) ^ 2 / 4) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  refine norm_inner_le_halfSobolev_of_weak hlam
    (fmul (measurable_halfWeight lam).inv (abs_inv_halfWeight_le hlam)) (inner_fmul _ _)
    (C₀ := (√lam)⁻¹) (C₁ := 2 * π * π⁻¹) (by positivity)
    (norm_fmul_le (measurable_halfWeight lam).inv (abs_inv_halfWeight_le hlam)) ?_ f
  intro j u ψ
  have hm : Measurable fun ξ : E3 => inner ℝ ξ (ej j) * (halfWeight lam ξ)⁻¹ :=
    (by fun_prop : Measurable fun ξ : E3 => inner ℝ ξ (ej j)).mul (measurable_halfWeight lam).inv
  have key := weak_bound_fmul (v := ej j) (measurable_halfWeight lam).inv
    (abs_inv_halfWeight_le hlam) hm (abs_inner_ej_inv_halfWeight_le hlam j) (u.toLp 2) ψ
  exact key

/-- The constant of the non-vacuity example is `2`. -/
example {lam : ℝ} (hlam : 0 < lam) :
    √(lam * ((√lam)⁻¹) ^ 2 + 3 * (2 * π * π⁻¹) ^ 2 / 4) = 2 := by
  have h1 : lam * ((√lam)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hlam.le, mul_inv_cancel₀ hlam.ne']
  have h2 : 2 * π * π⁻¹ = 2 := by field_simp
  rw [h1, h2, show (1 : ℝ) + 3 * 2 ^ 2 / 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The coordinate decomposition `‖ξ‖² = Σ ⟨ξ, e_j⟩²` at a point. -/
example : ‖(EuclideanSpace.single 1 (2 : ℝ) : E3)‖ ^ 2 =
    ∑ j : Fin 3, inner ℝ (EuclideanSpace.single 1 (2 : ℝ) : E3) (ej j) ^ 2 :=
  sum_inner_ej_sq _

/-- The bumps are `1` on the ball of radius `N + 1`, so the cut-off disappears as `N → ∞`. -/
example (N : ℕ) : (bumpN N : E3 → ℝ) 0 = 1 := bumpN_eq_one (by simp; positivity)

end Controls
