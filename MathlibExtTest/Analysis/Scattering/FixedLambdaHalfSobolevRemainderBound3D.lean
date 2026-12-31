/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D`
-/

open MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open scoped SchwartzMap FourierTransform

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.norm_iterate_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_iterate_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.norm_pow_two_pow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pow_two_pow_le

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.norm_apply_le_of_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_apply_le_of_iterate

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.abs_re_inner_le_of_iterate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_re_inner_le_of_iterate

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.norm_inner_le_halfNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfNorm

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.alg_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alg_upper

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.det_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.frame_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frame_lower

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.integrable_genOp_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_genOp_prod

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.fourier_genOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_genOp

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.AnisoAdm.inner_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.inner_upper

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.AnisoAdm.symbol_upper_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.symbol_upper_raw

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.AnisoAdm.symbol_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.symbol_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.AnisoAdm.symbol_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.symbol_upper

/--
info: 'MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D.AnisoAdm.aniso_normal_op_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.aniso_normal_op_H1


-- The absorption lemma is sharp on scalars: `P = 2`, `Q = 1/2`, `R = c` real with `4 |c| ≤ ε`
-- gives `|c| ‖f‖² ≤ ε ‖f / 2‖²`, i.e. exactly `4 |c| ≤ ε`.
example (c ε : ℝ) (hε : 0 ≤ ε) (hc : 4 * |c| ≤ ε) (f : ℂ) :
    ‖inner ℂ ((c : ℂ) • f) f‖ ≤ ε * ‖(1 / 2 : ℂ) • f‖ ^ 2 := by
  have := norm_inner_le_halfNorm (𝕜 := ℂ) ((c : ℂ) • LinearMap.id) ((2 : ℂ) • LinearMap.id)
    ((1 / 2 : ℂ) • LinearMap.id)
    (fun u v => by simp; ring)
    (fun u v => by simp [map_ofNat]; ring)
    (fun u => by simp) (fun u => by simp)
    (q := 1 / 2) (by norm_num) (fun u => by simp) hε
    (fun u => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, norm_smul]
      have : ‖(2 : ℂ) * (2 * (c : ℂ))‖ = 4 * |c| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg u)) f
  simpa using this

-- The identity frame satisfies the hypothesis with `a₀ = 1 / 2` (`det = 1`, `‖A‖²_F = 2`).
example (ξ : E3) : 1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX 1 ξ ^ 2 + etaY 1 ξ ^ 2 := by
  have := frame_lower 1 (by simp [frobSq]) ξ
  simp [frobSq] at this; norm_num at this ⊢; exact this

-- The headline applies with every hypothesis discharged: `κ ≡ 1`, `A = 1`, the `C_c^∞` cut-off
-- with `S = 3`, `λ = 1`, `f = 0` (smoke test).
example : ∫ ξ : E3, (1 + π ^ 2 * ‖ξ‖ ^ 2) *
    ‖𝓕 (anisoNormalOp 1 (fun _ => 1) (gaussCutoff (S := 3) (by norm_num)) 1
      ((0 : 𝓢(E3, ℂ)) : E3 → ℂ)) ξ‖ ^ 2 ≤
    9 * π ^ 4 * 1 / (1 * min 1 (min 1 (1 / 2))) * ∫ ξ : E3, ‖𝓕 ((0 : 𝓢(E3, ℂ)) : E3 → ℂ) ξ‖ ^ 2 :=
  (AnisoAdm.aniso_normal_op_H1 (anisoAdm_gaussCutoff one_pos continuous_const one_pos
    (fun _ => le_rfl) (fun _ => le_rfl) (by norm_num)) 1 (by norm_num)
    (fun ξ => by have := frame_lower 1 (by simp [frobSq]) ξ; simp [frobSq] at this; norm_num at this ⊢; exact this) 0).2
