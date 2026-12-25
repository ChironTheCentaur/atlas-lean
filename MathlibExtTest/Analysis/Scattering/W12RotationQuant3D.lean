/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12RotationQuant3D

open MathlibExt.Analysis.Scattering.W12RotationQuant3D

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.measurable_sqG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_sqG

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.ofReal_rotMeanSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_rotMeanSq

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.continuous_rot_smul_circB'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_rot_smul_circB'

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_ofReal_rotMeanSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_ofReal_rotMeanSq

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.sph_univ_mul_sphAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sph_univ_mul_sphAvg

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_closedBall_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_Ioc_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Ioc_sq

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_closedBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_le

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_closedBall_sq_le_of_rotMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_sq_le_of_rotMean

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_closedBall_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_one

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.rotMeanSq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotMeanSq_one

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_closedBall_sq_le_of_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_sq_le_of_link

/--
info: 'MathlibExt.Analysis.Scattering.W12RotationQuant3D.lintegral_closedBall_sq_eq_zero_of_traceDecay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_sq_eq_zero_of_traceDecay

open MeasureTheory in
/-- The constant `4π/3` cannot be lowered to `4`: for `k ≡ 1` and `ρ = 1` the ball integral is
`4π/3 > 4`, while every Haar mean is `1`. -/
example : ENNReal.ofReal 4 <
    ∫⁻ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ENNReal.ofReal (‖(fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℂ)) ξ‖ ^ 2) := by
  rw [lintegral_closedBall_one zero_le_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  nlinarith [Real.pi_gt_three]
