/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Geometry.Manifold.IsometricSpiralFoliation3D

/-!
# Tests for `IsometricSpiralFoliation3D`: axiom guards and non-vacuity checks

Confirms that all twenty exported theorems of `IsometricSpiralFoliation3D` depend only on
`[propext, Classical.choice, Quot.sound]`, and verifies concrete non-vacuity instantiations
for the continuous SVF flow, 16-step explicit-Euler non-folding and sharpness witnesses,
anisotropic Jacobian bounds, global Hadamard diffeomorphism wrapper, and normal-collapse
counterexample.
-/

set_option autoImplicit false

namespace MathlibExtTest.Geometry.Manifold.IsometricSpiralFoliation3D

open MathlibExt.Geometry.Manifold.IsometricSpiralFoliation3D
open scoped NNReal

private theorem touch {P : Prop} (_ : P) : True := trivial

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete nontrivial SVF witness: `v(x) = x` with exact flow `Φ(t, x) = exp t • x`. -/
private theorem expFlow_isSVFFlow :
    IsSVFFlow (fun x : E3 => x) (fun t x => Real.exp t • x) where
  init x := by simp only [Real.exp_zero, one_smul]
  hasDerivAt x t _ := (Real.hasDerivAt_exp t).smul_const x

/-- Non-vacuity: continuous SVF bi-Lipschitz bound on the exponential flow (`L = 1`). -/
example (x y : E3) :
    Real.exp (-(1 : ℝ)) * ‖x - y‖ ≤ ‖Real.exp 1 • x - Real.exp 1 • y‖ ∧
      ‖Real.exp 1 • x - Real.exp 1 • y‖ ≤ Real.exp 1 * ‖x - y‖ := by
  simpa only [NNReal.coe_one] using
    svf_flow_biLipschitz (L := 1) LipschitzWith.id expFlow_isSVFFlow x y

/-- Non-vacuity: continuous SVF global bijectivity on the exponential flow. -/
example : Function.Bijective (fun x : E3 => Real.exp 1 • x) :=
  svf_flow_bijective (L := 1) LipschitzWith.id expFlow_isSVFFlow

/-- Non-vacuity: 16-step explicit-Euler SVF (`L = 1 < 16`) is globally bijective. -/
example : Function.Bijective (eulerSVF (fun x : E3 => x) 16) :=
  (discrete_euler_svf_biLipschitz (L := 1) (N := 16) LipschitzWith.id
    (by norm_num) (by norm_num)).1

/-- Non-vacuity: sharpness witness instantiates at `N = 16` (`v(x) = -16 • x` folds). -/
example : ¬ Function.Injective (eulerSVF (fun x : E3 => -((16 : ℝ) • x)) 16) :=
  (euler_svf_folds_at_N_eq_L (N := 16) (by norm_num)).2.2

/-- Non-vacuity: exact tangential isometry (`id`) has zero tangential distortion and unit
normal stretch. -/
private theorem id_tangentialDistortionSq_zero :
    tangentialDistortionSq (EuclideanSpace.basisFun (Fin 3) ℝ)
      (ContinuousLinearMap.id ℝ E3) = 0 := by
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold tangentialDistortionSq tangentialGram
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.one_apply, h0, h1, ↓reduceIte, ite_eq_right h01,
    ite_eq_right h10, sub_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0,
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 1,
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
  ring

private theorem id_normalStretch_one :
    normalStretch (EuclideanSpace.basisFun (Fin 3) ℝ)
      (ContinuousLinearMap.id ℝ E3) = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdet := abs_det_eq_sqrt_det_tangentialGram_mul_normalStretch b
    (ContinuousLinearMap.id ℝ E3)
  have hid : (ContinuousLinearMap.id ℝ E3).det = 1 := LinearMap.det_id
  have h0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have hgram : (tangentialGram b (ContinuousLinearMap.id ℝ E3)).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [tangentialGram, Matrix.of_apply, h0, h1, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, b.orthonormal.1 0, b.orthonormal.1 1,
      b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
      b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)]
    ring
  rw [hid, abs_one, hgram, Real.sqrt_one, one_mul] at hdet
  exact hdet.symm

/-- Non-vacuity: global diffeomorphism certification applies concretely to `id : E3 → E3`. -/
example : Function.Injective (id : E3 → E3) := by
  refine global_injective_of_anisotropic_bounds id contDiff_id isProperMap_id ?_
  intro x
  refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ, ?_, ?_⟩
  · rw [fderiv_id, id_tangentialDistortionSq_zero]
    norm_num
  · rw [fderiv_id, id_normalStretch_one]
    norm_num

/-- Non-vacuity: normal-collapse semantic counterexample confirms necessity of `λ_n⊥ > 0`. -/
example : ¬ Function.Injective normalCollapseCLM :=
  normal_collapse_zero_tangential_distortion.2.2.2

/-! ### Consolidated Axiom Guard -/

private theorem svf_exports_guard : True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨touch @svf_flow_left_inv, touch @svf_flow_right_inv, touch @svf_flow_bijective,
    touch @svf_flow_biLipschitz, touch @svf_sheet_separation,
    touch @svf_flow_hasFDerivAt_and_deriv_bounds⟩

private theorem euler_exports_guard : True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨touch @scalingSquaringSVF_succ, touch @eulerStep_biLipschitz, touch @eulerStep_bijective,
    touch @discrete_euler_svf_biLipschitz, touch @euler_svf_error_le,
    touch @euler_svf_folds_at_N_eq_L⟩

private theorem anisotropic_exports_guard :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨touch @tangential_biLipschitz_of_distortion,
    touch @abs_det_eq_sqrt_det_tangentialGram_mul_normalStretch,
    touch @det_tangentialGram_ge_of_distortion,
    touch @abs_det_ge_of_anisotropic_bounds,
    touch @anisotropic_foliation_jacobian_bounds,
    touch @global_diffeo_of_anisotropic_bounds,
    touch @global_injective_of_anisotropic_bounds,
    touch @normal_collapse_zero_tangential_distortion⟩

/-- Combined axiom guard covering all twenty main exports of `IsometricSpiralFoliation3D`
in one traversal. -/
public theorem all_exports_axiom_guard : True ∧ True ∧ True :=
  ⟨touch svf_exports_guard, touch euler_exports_guard, touch anisotropic_exports_guard⟩

/--
info: 'MathlibExtTest.Geometry.Manifold.IsometricSpiralFoliation3D.all_exports_axiom_guard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_exports_axiom_guard

end MathlibExtTest.Geometry.Manifold.IsometricSpiralFoliation3D
