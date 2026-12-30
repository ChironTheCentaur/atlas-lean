/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D`

Axiom hygiene of the main results, and controls showing the hypotheses and constants are
load-bearing:

* Korn's inequality is an integrated statement: pointwise, `|symPart D|² ≥ ½ |D|²` fails (an
  antisymmetric `D` has `symPart D = 0`), so the integration by parts is load-bearing.
* `symPart` is not injective, so the split identifies the potential through Korn's inequality on
  `H¹₀` Jacobians, not through the pointwise map.
-/

namespace MathlibExtTest.Analysis.Scattering.SolenoidalGaugeDecomposition3D

open MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.korn_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms korn_identity

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.korn_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms korn_inequality

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.integral_frob_jac_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_frob_jac_transpose

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.integral_fderiv_mul_fderiv_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fderiv_mul_fderiv_swap

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.norm_sq_le_two_mul_symL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_le_two_mul_symL2

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.isClosed_range_symH10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_range_symH10

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.potClosure_eq_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms potClosure_eq_range

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.isWeaklySolenoidal_iff_mem_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeaklySolenoidal_iff_mem_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.exists_solenoidal_potential_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_solenoidal_potential_split

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.solenoidal_potential_split_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solenoidal_potential_split_unique

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.ae_symm_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_symm_of_split

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.quadForm_symGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadForm_symGrad

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.integral_symGrad_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_symGrad_curve

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.integral_symGrad_line_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_symGrad_line_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.IsTestField.integral_symGrad_chord_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTestField.integral_symGrad_chord_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.IsTestField.rayTransform_add_symGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTestField.rayTransform_add_symGrad

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.integral_sq_le_poincare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_le_poincare

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.IsTestField.norm_sq_component_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTestField.norm_sq_component_le

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.exists_h10_field_of_mem_h10Jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_h10_field_of_mem_h10Jac

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.memH10On_of_mem_h10Jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memH10On_of_mem_h10Jac

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.exists_solenoidal_h10_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_solenoidal_h10_split

/--
info: 'MathlibExt.Analysis.Scattering.SolenoidalGaugeDecomposition3D.split_of_symGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms split_of_symGrad

/-- The antisymmetric matrix `e₀ ⊗ e₁ - e₁ ⊗ e₀`. -/
def antiD : M3 := Matrix.of fun i j =>
  if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem symPart_antiD : symPart antiD = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symPart, antiD, Function.swap]

theorem frob_antiD : frob antiD antiD = 2 := by
  simp [frob, antiD, Fin.sum_univ_three]
  norm_num

/-- Control: Korn's inequality does not hold pointwise. -/
theorem korn_not_pointwise :
    ¬ ∀ D : M3, (1 / 2) * frob D D ≤ frob (symPart D) (symPart D) := by
  intro h
  have := h antiD
  rw [symPart_antiD, frob_antiD] at this
  simp [frob] at this
  norm_num at this

/-- Control: the symmetric part kills rotations, so `dˢv` does not determine `Dv` pointwise. -/
theorem symPart_not_injective : ¬ Function.Injective symPart := by
  intro h
  have h0 : symPart (0 : M3) = 0 := by ext i j; simp [symPart]
  have := h (symPart_antiD.trans h0.symm)
  have h01 := congrArg (fun A : M3 => A 0 1) this
  simp [antiD] at h01

end MathlibExtTest.Analysis.Scattering.SolenoidalGaugeDecomposition3D
