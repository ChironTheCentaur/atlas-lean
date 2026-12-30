/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D`
-/

open MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D
open MeasureTheory Real Set Metric

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.radial_part' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radial_part

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.integral_invSq_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_invSq_ball

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.le_of_forall_scaling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_of_forall_scaling

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.invSqProfile_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invSqProfile_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.measurable_invSqProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_invSqProfile

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.integral_invSq_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_invSq_shift

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.integral_invSq_shift'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_invSq_shift'

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.pairKernel_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pairKernel_apply

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.schur_ball_invSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schur_ball_invSq

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.hasLineDerivAt_kerE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasLineDerivAt_kerE

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.abs_dkerE_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_dkerE_le

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.invSqProfile_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invSqProfile_of_mem_ball

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.abs_kerE_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_kerE_le

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.integrable_of_invSq_dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_invSq_dom

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.integral_kerE_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_kerE_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.weak_fderiv_kernel_op' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_fderiv_kernel_op

/--
info: 'MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D.kernel_op_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_op_L2

/-! ### Controls -/

/-- The polar integral at radius `1`: `∫_{|z|<1} |z|⁻² = 4π`. -/
example : ∫ z : E3, invSqProfile 1 ‖z‖ = 4 * π := by
  simpa using (integral_invSq_ball 1 one_pos).2

/-- The profile is `r⁻²` inside and `0` outside. -/
example : invSqProfile 2 1 = 1 ∧ invSqProfile 2 3 = 0 := by
  constructor <;> norm_num [invSqProfile, indicator]

/-- Discriminating control: a kernel with nonzero diagonal value (`c ≡ 1`, the Calderón–Zygmund
case of piece B) violates the vanishing hypothesis for every `C₀`. -/
example (C₀ : ℝ) (x : E3) : ¬ (|(fun _ _ : E3 => (1 : ℝ)) x x| ≤ C₀ * ‖x - x‖) := by
  simp

/-- Non-vacuity: the hypotheses of the headline hold for `c(x,y) = ⟨w, x - y⟩`, which vanishes on
the diagonal, with `C₀ = C₁ = ‖w‖`. -/
example (w : E3) {L : ℝ} (hL : 0 < L) {u : E3 → ℝ} (hu : MemLp u 2)
    (hu0 : ∀ y ∉ ball (0 : E3) L, u y = 0) {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφs : tsupport φ ⊆ ball (0 : E3) L) (v : E3) :
    |∫ x, (∫ y, kerE (fun x y => inner ℝ w (x - y)) 0 x y * u y) * fderiv ℝ φ x v| ≤
      8 * π * L * ((‖w‖ + 2 * ‖w‖) * ‖v‖) * (√(∫ y, u y ^ 2) * √(∫ x, φ x ^ 2)) := by
  refine (weak_fderiv_kernel_op (c' := fun _ _ => innerSL ℝ w) hL (norm_nonneg w) (norm_nonneg w)
    (by fun_prop) continuous_const ?_ ?_ ?_ hu hu0 hφ hφs v).2
  · intro x y
    have h := ((innerSL ℝ w).hasFDerivAt (x := x - y)).comp x ((hasFDerivAt_id x).sub_const y)
    exact h
  · intro x _ y _
    rw [mul_comm]
    exact abs_real_inner_le_norm w (x - y) |>.trans (le_of_eq (mul_comm _ _))
  · intro x _ y _
    exact (innerSL_apply_norm ℝ w).le
