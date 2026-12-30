/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open scoped SchwartzMap ComplexConjugate

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.integral_rotate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_rotate

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.angular_gaussian_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angular_gaussian_upper

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.gaussian_s_integral_coef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussian_s_integral_coef

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.gen_quadratic_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gen_quadratic_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.AnisoAdm.genSymbol_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.genSymbol_eq

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.AnisoAdm.inner_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.inner_lower

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.alg_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alg_err

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.alg_main' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alg_main

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.AnisoAdm.symbol_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.symbol_lower

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.AnisoAdm.quadratic_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.quadratic_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.AnisoAdm.aniso_normal_op_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.aniso_normal_op_elliptic

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.AnisoAdm.aniso_normal_op_Hminushalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.aniso_normal_op_Hminushalf

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.cutoff_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_threshold

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.anisoAdm_gaussCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anisoAdm_gaussCutoff

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.aniso_cutoff_normal_op_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_cutoff_normal_op_elliptic

/-! Controls and non-vacuity. -/

-- The `C_c^∞` cut-off really is cut off: it vanishes at `|s| = 2S`, where `e^{-s²} > 0`.
example : gaussCutoff (S := 1) one_pos 2 = 0 ∧ 0 < Real.exp (-(2 : ℝ) ^ 2) :=
  ⟨gaussCutoff_eq_zero one_pos (by norm_num), Real.exp_pos _⟩

-- The explicit threshold `√(2 log (6 π e)) ≈ 2.81` is met by `S = 3` for `κ ≡ 1`
-- (`K = κ_min = 1`).
theorem threshold_three : √(2 * Real.log (6 * π * Real.exp 1 * 1 / 1)) ≤ 3 := by
  have hpi := Real.pi_lt_d2
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hR : 0 < 6 * π * Real.exp 1 * 1 / 1 := by positivity
  have hh : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h92 : Real.exp (9 / 2) = Real.exp 1 ^ 4 * Real.exp (1 / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hlog : Real.log (6 * π * Real.exp 1 * 1 / 1) ≤ 9 / 2 := by
    rw [Real.log_le_iff_le_exp hR, h92]
    have h4 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he'.le 4
    nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2 : ℝ)]
  rw [show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

-- The headline applies with every hypothesis discharged: `κ ≡ 1`, `A = 1`, `S = 3`, the
-- `C_c^∞` cut-off, `λ = 1` (smoke test with `f = 0`).
example : (∫ z, conj ((0 : 𝓢(E3, ℂ)) z) *
    anisoNormalOp 1 (fun _ => 1) (gaussCutoff (S := 3) (by norm_num)) 1 (0 : 𝓢(E3, ℂ)) z).im = 0 :=
  (aniso_cutoff_normal_op_elliptic one_pos continuous_const one_pos (fun _ => le_rfl)
    (fun _ => le_rfl) (by norm_num) threshold_three 1 0).1

-- The anisotropic hypotheses hold for a genuinely non-constant `κ(θ) = 2 + cos θ`.
example : AnisoAdm 1 1 3 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 3) (by norm_num)) :=
  anisoAdm_gaussCutoff one_pos (by fun_prop) one_pos
    (fun θ => by linarith [Real.neg_one_le_cos θ]) (fun θ => by linarith [Real.cos_le_one θ])
    (by norm_num)
