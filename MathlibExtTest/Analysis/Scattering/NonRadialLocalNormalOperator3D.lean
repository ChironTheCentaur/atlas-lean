/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D` (`NC-8`)
-/

open MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D.nonradial_conjugated_gaussian_localization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_conjugated_gaussian_localization_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D.uv_full_sym2_symbol_elliptic_lower_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uv_full_sym2_symbol_elliptic_lower_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D.uv_conjugated_normal_op_sym2_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uv_conjugated_normal_op_sym2_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D.nonradial_3d_transverse_slice_nonfactorized_obstruction_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_3d_transverse_slice_nonfactorized_obstruction_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D.suv_local_to_global_outer_shell_layer_stripping_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms suv_local_to_global_outer_shell_layer_stripping_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialLocalNormalOperator3D.nonRadialAnisoCurvedMetric3D_oscillatory_flat_bump_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_oscillatory_flat_bump_witness_3D

/-- Concrete non-vacuity smoke test: instantiate the infinitely oscillating non-factorized
flat-bump witness at `ε = 1 / 10, c = -1 / 10`. -/
example := nonRadialAnisoCurvedMetric3D_oscillatory_flat_bump_witness_3D
  (ε := (1 / 10 : ℝ)) (c := -(1 / 10 : ℝ)) (by norm_num) (by norm_num)
