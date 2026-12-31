/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory
open scoped SchwartzMap ComplexConjugate

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.angular_gaussian_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angular_gaussian_lower

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.angular_gaussian_rotated_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angular_gaussian_rotated_lower

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.gaussian_t_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussian_t_integral

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.gaussian_s_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussian_s_integral

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.frozenSymbol_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frozenSymbol_lower

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.integral_weight_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_weight_phase

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.shift_parseval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shift_parseval

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.frozen_quadratic_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frozen_quadratic_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.integrable_frozenNormalOp_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_frozenNormalOp_integrand

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.frozen_normal_op_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frozen_normal_op_elliptic

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.frozen_normal_op_Hminushalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frozen_normal_op_Hminushalf

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D.frozen_normal_op_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frozen_normal_op_injective

/-! Controls: the hypotheses are needed. -/

-- `λ = 0` is outside the theorem: the `t`-weight is then not integrable.
example : ¬ Integrable (fun t : ℝ => Real.exp (-(0 : ℝ) * t ^ 2)) := by
  have h : (fun t : ℝ => Real.exp (-(0 : ℝ) * t ^ 2)) = fun _ => (1 : ℝ) := by
    funext t; simp
  rw [h, integrable_const_iff]
  simp [isFiniteMeasure_iff]

-- The symbol is strictly positive everywhere (non-vacuity of the lower bound).
example (ξ : E3) : 0 < frozenSymbol 1 ξ :=
  lt_of_lt_of_le (by positivity) (frozenSymbol_lower one_pos ξ)

-- The headline applies to an actual Schwartz function (here `f = 0`, a smoke test of the API).
example : (∫ z, conj ((0 : 𝓢(E3, ℂ)) z) * frozenNormalOp 1 (0 : 𝓢(E3, ℂ)) z).im = 0 :=
  (frozen_normal_op_elliptic one_pos 0).1
