/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D`
-/

open MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MeasureTheory Real
open scoped FourierTransform SchwartzMap ComplexConjugate

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.householder_householder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms householder_householder

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.vecOp_eq_genOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecOp_eq_genOp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.grad_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_eq

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.norm_fourier_lineDeriv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_lineDeriv_sq

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.sum_inner_unitVec_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_inner_unitVec_sq

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.sum_norm_fourier_grad_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_fourier_grad_sq

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.vec_quadratic_form_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vec_quadratic_form_eq

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.vec_form_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vec_form_coercive

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.anisoDir_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anisoDir_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.vecWeight_launchVecWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecWeight_launchVecWeight

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.launch_vec_form_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launch_vec_form_coercive

/--
info: 'MathlibExt.Analysis.Scattering.FrozenVectorNormalOperator3D.exists_launch_cutoff_vec_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_launch_cutoff_vec_coercive

/-- `P_v P_v = ‖v‖⁴` on a concrete vector: `v = (0, 0, 2)`, so `‖v‖⁴ = 16`. -/
example : householder !₂[0, 0, 2] (householder !₂[0, 0, 2] ![1, Complex.I, 3]) =
    ((‖(!₂[0, 0, 2] : E3)‖ ^ 4 : ℝ) : ℂ) • ![1, Complex.I, 3] :=
  householder_householder _ _

/-- The identity frame is invertible, so its directions never vanish. -/
example (θ s : ℝ) : anisoDir (1 : Matrix (Fin 2) (Fin 2) ℝ) θ s ≠ 0 :=
  anisoDir_ne_zero (by simp) θ s

/-- Non-vacuity: the headline applies to the constant bending `α = 1` and the identity frame. -/
example : ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ∀ f : 𝓢(E3, ℂ),
    gaussConst 1 / 2 / √(1 + frobSq (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      ∫ ξ, 4 * π ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
        (∑ i, ∫ z, conj (grad f z i) *
          vecOp (launchVecWeight (fun _ => 1) ψ 1) (anisoDir 1) (grad f) z i).re := by
  obtain ⟨S₀, h⟩ := exists_launch_cutoff_vec_coercive (α₀ := 1) (α₁ := 1) one_pos le_rfl
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, -, -, -, -, hψ⟩ := h S hS
  exact ⟨ψ, hψ (fun _ => 1) ⟨one_pos, continuous_const, fun _ => le_rfl, fun _ => le_rfl⟩ 1
    (by simp)⟩
