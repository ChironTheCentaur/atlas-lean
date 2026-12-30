/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D`
-/

open MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.tensor_symbol_augmented_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensor_symbol_augmented_lower

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.tensorSymbolForm_frame_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorSymbolForm_frame_lower

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.augConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms augConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.penalty_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms penalty_key

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.box_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_lower

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.lintegral_region_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_region_le

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.lintegral_cyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_cyl

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.gram_quad_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_quad_lower

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.exists_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_frame

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.frob_frame3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frob_frame3

/--
info: 'MathlibExt.Analysis.Scattering.AugmentedSolenoidalTensorEllipticity3D.mulVecSq_eq_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulVecSq_eq_frame

/-! Non-vacuity: the identity tensor is symmetric with `‖1‖²_F = 3`, so the headline gives a
strictly positive lower bound for every frequency `ξ` and every `λ > 0`. -/

example : frob (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by
  simp [frob, Matrix.one_apply]

example (lam : ℝ) (hlam : 0 < lam) (ξ : E3) :
    0 < tensorSymbolForm lam ξ 1 + mulVecSq 1 ξ / ((1 + ‖ξ‖ ^ 2) * √(1 + ‖ξ‖ ^ 2)) := by
  have h := tensor_symbol_augmented_lower hlam (Matrix.isSymm_one) ξ
  have hf : frob (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by
    simp [frob, Matrix.one_apply]
  have hpos : 0 < augConst lam / √(lam + Real.pi ^ 2 * ‖ξ‖ ^ 2) * frob 1 := by
    rw [hf]
    have := augConst_pos hlam
    have : 0 < √(lam + Real.pi ^ 2 * ‖ξ‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    positivity
  linarith

/-! The constant is explicit: at `λ = π²` the frequency factor `min 1 (√λ/π)` is `1`. -/

example : augConst (Real.pi ^ 2) = min (√Real.pi / (64800 * Real.exp 7)) (1 / 2) := by
  simp [augConst, Real.sqrt_sq Real.pi_pos.le]

/-! A solenoidal witness: `ξ = (0, 0, X)` and `H = diag(1, 1, 0)` give `H ξ = 0`, so the penalty
vanishes and the bound comes from the tensor form `Q_λ` alone. -/

example (lam : ℝ) (hlam : 0 < lam) (X : ℝ) :
    augConst lam / √(lam + Real.pi ^ 2 * ‖(!₂[0, 0, X] : E3)‖ ^ 2) * 2 ≤
      tensorSymbolForm lam !₂[0, 0, X] (Matrix.diagonal ![1, 1, 0]) := by
  have hH : (Matrix.diagonal ![(1 : ℝ), 1, 0]).IsSymm := Matrix.isSymm_diagonal _
  have h := tensor_symbol_augmented_lower hlam hH !₂[0, 0, X]
  have hf : frob (Matrix.diagonal ![(1 : ℝ), 1, 0]) = 2 := by
    simp [frob, Fin.sum_univ_three, Matrix.diagonal]; norm_num
  have hm : mulVecSq (Matrix.diagonal ![(1 : ℝ), 1, 0]) !₂[0, 0, X] = 0 := by
    simp [mulVecSq, Fin.sum_univ_three, Matrix.diagonal]
  rw [hf, hm, zero_div, add_zero] at h
  exact h
