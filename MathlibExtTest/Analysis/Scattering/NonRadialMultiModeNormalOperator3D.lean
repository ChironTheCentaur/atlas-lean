/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D` (`NC-11`)
-/

open MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D.curved_normal_op_sym2_wavevector_quantization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_normal_op_sym2_wavevector_quantization_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D.trig_2D_parseval_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trig_2D_parseval_finset

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D.sphericalCapFrame3D_properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphericalCapFrame3D_properties

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D.curved_cap_velocity_curvature_freeze_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_cap_velocity_curvature_freeze_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D.curved_cap_multimode_sym2_normal_op_quantization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_cap_multimode_sym2_normal_op_quantization_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialMultiModeNormalOperator3D.nonRadialAnisoCurvedMetric3D_multimode_quantization_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_multimode_quantization_witness_3D

/-- Concrete non-vacuity smoke test: instantiate the multi-mode curved spherical-cap 2-tensor
quantization witness on `nonRadialAnisoCurvedMetric3D (1 / 10)` with 3 distinct 2D modes
`{(1, 0), (0, 1), (1, 1)}`. -/
example := nonRadialAnisoCurvedMetric3D_multimode_quantization_witness_3D
  (ε := (1 / 10 : ℝ)) (by norm_num)
  ({(1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ))
  (by decide)
