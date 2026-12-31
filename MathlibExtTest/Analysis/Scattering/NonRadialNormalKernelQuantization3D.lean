/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

import MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D` (`NC-10`)
-/

open MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D.gaussian_cosine_fourier_integral_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaussian_cosine_fourier_integral_exact

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D.osculating_normal_op_equals_uv_sym2_symbol_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms osculating_normal_op_equals_uv_sym2_symbol_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D.truncated_vs_full_gaussian_trig_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncated_vs_full_gaussian_trig_error

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D.nonradial_curved_tensor_xray_stationary_phase_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonradial_curved_tensor_xray_stationary_phase_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D.curved_normal_op_sym2_quantization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_normal_op_sym2_quantization_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonRadialNormalKernelQuantization3D.nonRadialAnisoCurvedMetric3D_normal_op_quantization_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonRadialAnisoCurvedMetric3D_normal_op_quantization_witness_3D

/-- Concrete non-vacuity smoke test: instantiate the curved-metric 2-tensor normal-operator
quantization witness on `nonRadialAnisoCurvedMetric3D (1 / 10)` at tangential frequency `k = 1`. -/
example := nonRadialAnisoCurvedMetric3D_normal_op_quantization_witness_3D
  (ε := (1 / 10 : ℝ)) (k := 1) (by norm_num) (by norm_num)
