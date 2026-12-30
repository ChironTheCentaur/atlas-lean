/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D`
-/

open MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open scoped SchwartzMap

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.augmented_op_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms augmented_op_stability

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.augmented_op_stability_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms augmented_op_stability_sq

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.augmented_op_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms augmented_op_coercive

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.augmented_quadratic_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms augmented_quadratic_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.tensor_quadratic_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensor_quadratic_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.penalty_quadratic_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms penalty_quadratic_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.fourier_frozenTensorOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_frozenTensorOp

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.fourier_augmentedOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_augmentedOp

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.integrable_frozenTensorOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_frozenTensorOp

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.integral_weight_phase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_weight_phase_mul

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.sum_conj_symbolOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_conj_symbolOp

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.re_sum_conj_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_sum_conj_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.augForm_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms augForm_lower

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedFrozenTensorPlancherel3D.augmentedOp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms augmentedOp_symm

/-! The hypotheses are met by a genuine family: the scalar-diagonal field `hᵢⱼ = δᵢⱼ g` is a
symmetric Schwartz 2-tensor field for every Schwartz `g`, so the stability bound applies to it. -/

/-- The field `g · I`. -/
noncomputable def diagField (g : 𝓢(E3, ℂ)) : TensorField := fun i j => if i = j then g else 0

theorem diagField_isSymm (g : 𝓢(E3, ℂ)) : (diagField g).IsSymm := by
  intro i j; unfold diagField; by_cases h : i = j <;> simp [h, eq_comm]

example (lam : ℝ) (hlam : 0 < lam) (g : 𝓢(E3, ℂ)) :
    augConst lam * √(hMinusHalfSq lam (diagField g)) ≤
      √(hHalfSq lam (augmentedOp lam (diagField g))) :=
  augmented_op_stability hlam (diagField_isSymm g)

/-! An off-diagonal witness: `h₀₁ = h₁₀ = g`, all other entries `0`, is symmetric and not diagonal,
so it exercises the `ξᵢ ξₖ` cross terms of the penalty. -/

/-- The field with `g` in the `(0, 1)` and `(1, 0)` slots. -/
noncomputable def offDiagField (g : 𝓢(E3, ℂ)) : TensorField :=
  fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then g else 0

theorem offDiagField_isSymm (g : 𝓢(E3, ℂ)) : (offDiagField g).IsSymm := by
  intro i j; unfold offDiagField; congr 1; exact propext (by tauto)

example (lam : ℝ) (hlam : 0 < lam) (g : 𝓢(E3, ℂ)) :
    augConst lam * √(hMinusHalfSq lam (offDiagField g)) ≤
      √(hHalfSq lam (augmentedOp lam (offDiagField g))) :=
  augmented_op_stability hlam (offDiagField_isSymm g)

/-! The frozen Plancherel identity needs no symmetry: it holds for an arbitrary field. -/

example (lam : ℝ) (hlam : 0 < lam) (h : TensorField) :
    (tensorPairing h (frozenTensorOp lam h)).im = 0 := by
  rw [tensor_quadratic_form_eq hlam h, Complex.ofReal_im]

/-! The penalty multiplier is bounded by `1`, uniformly in the frequency. -/

example (ξ : E3) : |penaltyMult 0 2 ξ| ≤ 1 := abs_penaltyMult_le 0 2 ξ
