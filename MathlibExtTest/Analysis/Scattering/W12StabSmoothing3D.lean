/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabSmoothing3D

open MathlibExt.Analysis.Scattering.W12StabSmoothing3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.sq_inner_single_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_inner_single_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.integral_sq_sub_molH_le_modulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_sub_molH_le_modulus

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.integral_sq_sub_molH_le_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_sub_molH_le_omega

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.sq_mul_integral_sq_sub_molH_le_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_integral_sq_sub_molH_le_omega

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.sq_sub_molH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_sub_molH_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.lintegral_sq_sub_molH_le_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_sq_sub_molH_le_translate

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.sq_molH_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_molH_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.integral_sq_molKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sq_molKer

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.setLIntegral_sq_le_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setLIntegral_sq_le_of_bounded

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.setLIntegral_sq_le_lemmaU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setLIntegral_sq_le_lemmaU

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.sq_mul_sub_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_sub_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabSmoothing3D.lintegral_sq_mul_sub_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_sq_mul_sub_mul_le

/-! Non-vacuity: the hypotheses of the headline statements hold for `h = 0`, `a = 0`, `g = 0`. -/
example (T : ℝ) : ∫ x, ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x -
    MathlibExt.Analysis.Scattering.W12MollifiedFamily3D.molH T 0 x) ^ 2 ≤
      81 * MathlibExt.Analysis.Scattering.W12MollifiedFamily3D.molEps T ^ 2 * 0 :=
  integral_sq_sub_molH_le_modulus MeasureTheory.MemLp.zero (fun g _ _ v => by simp)
    MeasureTheory.MemLp.zero T le_rfl (fun z _ => by simp)

example (T : ℝ) : ∫⁻ x in {x | (1 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x ^ 2},
    ENNReal.ofReal ((0 : EuclideanSpace ℝ (Fin 3) → ℝ) x ^ 2) ≤
      2 * ENNReal.ofReal 0 + 2 * ENNReal.ofReal
        ((MathlibExt.Analysis.Scattering.W12MollifiedFamily3D.molEps T)⁻¹ ^ 3 *
          (∫ y, MathlibExt.Analysis.Scattering.W12MollifiedFamily3D.molKer 1 y ^ 2) *
            (∫ y, (0 : EuclideanSpace ℝ (Fin 3) → ℝ) y ^ 2) ^ 2 / 1) :=
  setLIntegral_sq_le_lemmaU T MeasureTheory.MemLp.zero one_pos (fun z _ => by simp)
