/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D`
-/

open MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D
open MathlibExt.Analysis.Scattering.AnisoCutoffTensorSymbolEllipticity3D
open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open Real

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.integrable_tensorBpIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.integrable_tensorBpIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.integral_t_gauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.integral_t_gauss

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.tensorGauss_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tensorGauss_eq

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.slopeLoss_mul_form_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.slopeLoss_mul_form_le

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.norm_tail_slope_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.norm_tail_slope_le

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.norm_tensorTail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.norm_tensorTail_le

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.tensorBpSymbol_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tensorBpSymbol_split

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.BendBounds.tensorBpSymbol_re_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms BendBounds.tensorBpSymbol_re_lower

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.exists_launch_cutoff_tensor_elliptic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_launch_cutoff_tensor_elliptic

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.launchTensorConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms launchTensorConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.one_add_sq_le_freqSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_add_sq_le_freqSq

/--
info: 'MathlibExt.Analysis.Scattering.LaunchCutoffTensorSymbolEllipticity3D.poly_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms poly_le_exp

/-! Smoke tests: a non-constant bending and a non-orthogonal frame. -/

/-- `α(θ) = 2 + cos θ ∈ [1, 3]` is an admissible bending. -/
theorem bend_two_add_cos : BendBounds 1 3 (fun θ => 2 + Real.cos θ) :=
  ⟨one_pos, by fun_prop, fun θ => by linarith [Real.neg_one_le_cos θ],
    fun θ => by linarith [Real.cos_le_one θ]⟩

/-- The headline for that bending and the shear frame `[[1, 1], [0, 2]]`: one `C_c^∞` launch
cut-off for every large radius. -/
example : ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, (∀ l, |l| ≤ S → ψ l = 1) ∧
    ∀ (H : Matrix (Fin 3) (Fin 3) ℝ), H.IsSymm → ∀ ξ : E3,
      launchTensorConst 1 3 !![1, 1; 0, 2] / 2 / √(1 + ‖ξ‖ ^ 2) * frob H ≤
        (tensorBpSymbol (fun θ => 2 + Real.cos θ) ψ !![1, 1; 0, 2] ξ H).re +
          mulVecSq H ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  obtain ⟨S₀, hS₀⟩ := exists_launch_cutoff_tensor_elliptic one_pos (by norm_num : (1 : ℝ) ≤ 3)
    (A := !![1, 1; 0, 2]) (by simp [Matrix.det_fin_two])
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, -, -, h1, -, hb⟩ := hS₀ S hS
  exact ⟨ψ, h1, hb _ bend_two_add_cos⟩

/-- The constant is positive in that instance (the bound is not vacuous). -/
example : 0 < launchTensorConst 1 3 !![1, 1; 0, 2] / 2 :=
  half_pos (launchTensorConst_pos one_pos (by norm_num) _)
