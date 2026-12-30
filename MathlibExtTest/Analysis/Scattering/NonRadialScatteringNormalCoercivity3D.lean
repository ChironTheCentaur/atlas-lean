/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D` (`NC-9`)
-/

open MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.schur_test_measure_bilinear_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schur_test_measure_bilinear_bound

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.nonradial_curved_grazing_xray_stationary_phase_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_curved_grazing_xray_stationary_phase_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.uv_curved_normal_op_scalar_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uv_curved_normal_op_scalar_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.uv_curved_normal_op_sym2_schur_kernel_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uv_curved_normal_op_sym2_schur_kernel_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.suv_curved_coercive_global_outer_shell_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms suv_curved_coercive_global_outer_shell_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialScatteringNormalCoercivity3D.nonRadialAnisoCurvedMetric3D_stationary_phase_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_stationary_phase_witness_3D

/-- Concrete non-vacuity smoke test: instantiate the non-radial curved stationary-phase witness at
`ε = 1 / 10`. -/
example := nonRadialAnisoCurvedMetric3D_stationary_phase_witness_3D
  (ε := (1 / 10 : ℝ)) (by norm_num)
