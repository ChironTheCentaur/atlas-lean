/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D`
-/

open MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (halfWeight measurable_halfWeight
  sqrt_le_halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (ej)
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.memLp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.mulOp_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_ae

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.inner_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.mulOp_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_sq_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_L2

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_mulOp_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mulOp_sq

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.integrable_norm_sq_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_sq_L2

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_mulOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mulOp_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.continuous_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.fmul_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fmul_apply

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.inner_fmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fmul

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.fmul_fmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fmul_fmul

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_fmul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fmul_sq

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.fmul_fmul_eq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fmul_fmul_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_fmul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fmul_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_inner_le_trunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_trunc

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_inner_le_halfSobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfSobolev

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.trunc_bound_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trunc_bound_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_inner_le_halfSobolev_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfSobolev_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.toLp_smulLeft_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toLp_smulLeft_eq

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_inner_self_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_self_L2

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_inner_mulOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_mulOp_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.integral_cutoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cutoff_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.integral_inner_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_inner_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.fourier_side_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_side_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.wSq_le_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wSq_le_aux

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.wSq_le_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wSq_le_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.weak_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_extend

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.trunc_bound_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trunc_bound_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_inner_le_halfSobolev_of_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfSobolev_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.inner_smulLeft_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_smulLeft_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.weak_bound_fmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_bound_fmul

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_symVec_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_symVec_sq

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.symVec_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symVec_add

/--
info: 'MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D.norm_inner_le_halfSobolev_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfSobolev_tensor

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

/-- Non-vacuity of the vector headline, for any `F`: `R = 𝓕⁻¹ w⁻¹ 𝓕` with
`w = √(λ + π²|ξ|²)` meets every hypothesis, with `C₀ = λ^{-1/2}` and `C₁ = 2π · π⁻¹ = 2`. -/
theorem instance_halfSobolev {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, F)) :
    ‖⟪fmul (F := F) (measurable_halfWeight lam).inv (abs_inv_halfWeight_le hlam) (f.toLp 2),
        f.toLp 2⟫‖ ≤
      √(lam * ((√lam)⁻¹) ^ 2 + 3 * (2 * π * π⁻¹) ^ 2 / 4) *
        ∫ ξ, ‖𝓕 (f : E3 → F) ξ‖ ^ 2 / halfWeight lam ξ := by
  have hW : ∀ j (u ψ : 𝓢(E3, F)),
      ‖⟪(∂_{ej j} ψ).toLp 2, fmul (F := F) (measurable_halfWeight lam).inv
        (abs_inv_halfWeight_le hlam) (u.toLp 2)⟫‖ ≤
        2 * π * π⁻¹ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖ := by
    intro j u ψ
    have hm : Measurable fun ξ : E3 => inner ℝ ξ (ej j) * (halfWeight lam ξ)⁻¹ :=
      (by fun_prop : Measurable fun ξ : E3 => inner ℝ ξ (ej j)).mul
        (measurable_halfWeight lam).inv
    have k2 := weak_bound_fmul (F := F) (v := ej j) (B := π⁻¹) (measurable_halfWeight lam).inv
      (abs_inv_halfWeight_le hlam) hm (abs_inner_ej_inv_halfWeight_le hlam j) (u.toLp 2) ψ
    exact k2
  have key := norm_inner_le_halfSobolev_of_weak hlam
    (fmul (F := F) (measurable_halfWeight lam).inv (abs_inv_halfWeight_le hlam))
    (inner_fmul _ _) (C₀ := (√lam)⁻¹) (C₁ := 2 * π * π⁻¹) (by positivity)
    (norm_fmul_le _ _) hW f
  exact key

/-- The same on symmetric 2-tensor fields (`F = ℂ⁶ ≅ Sym²(ℂ³)`). -/
example {lam : ℝ} (hlam : 0 < lam) (f : 𝓢(E3, C6)) :
    ‖⟪fmul (F := C6) (measurable_halfWeight lam).inv (abs_inv_halfWeight_le hlam) (f.toLp 2),
        f.toLp 2⟫‖ ≤
      √(lam * ((√lam)⁻¹) ^ 2 + 3 * (2 * π * π⁻¹) ^ 2 / 4) *
        ∫ ξ, ‖𝓕 (f : E3 → C6) ξ‖ ^ 2 / halfWeight lam ξ :=
  instance_halfSobolev hlam f

/-- The constant of the non-vacuity example is `2`. -/
example {lam : ℝ} (hlam : 0 < lam) :
    √(lam * ((√lam)⁻¹) ^ 2 + 3 * (2 * π * π⁻¹) ^ 2 / 4) = 2 := by
  have h1 : lam * ((√lam)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hlam.le, mul_inv_cancel₀ hlam.ne']
  have h2 : 2 * π * π⁻¹ = 2 := by field_simp
  rw [h1, h2, show (1 : ℝ) + 3 * 2 ^ 2 / 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The symmetric matrix with every entry `1` has Frobenius norm `3`, and so does its image
under `symVec`. -/
example : ‖symVec (Matrix.of fun _ _ => (1 : ℂ))‖ ^ 2 = 9 := by
  rw [norm_symVec_sq (by ext i j; rfl)]
  simp; norm_num

/-- Without the `√2` weights the off-diagonal entries would count once, not twice: the plain
upper-triangle vector of the all-ones matrix has norm `√6`, not `3`. -/
example : ‖(!₂[1, 1, 1, 1, 1, 1] : C6)‖ ^ 2 = 6 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_six]; norm_num

end Controls
