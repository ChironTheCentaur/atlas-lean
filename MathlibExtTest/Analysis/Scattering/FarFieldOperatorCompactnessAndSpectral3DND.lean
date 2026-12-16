/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND

/-!
# Axiom-Hygiene Tests for `FarFieldOperatorCompactnessAndSpectral3DND`

Verifies that every theorem of the far-field compactness & spectral module (Track Z, rung Z2)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND

open MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.integral_norm_le_sqrt_mul_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_sqrt_mul_norm

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.integrable_kernel_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_kernel_mul

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.continuous_kernelOpRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_kernelOpRaw

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.norm_kernelOpRaw_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kernelOpRaw_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.memLp_kernelOpRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_kernelOpRaw

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.norm_toLp_kernelOpRaw_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_toLp_kernelOpRaw_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.kernelOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.norm_kernelOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_kernelOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.kernelOp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelOp_add

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.kernelOp_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelOp_smul

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.kernelOpCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelOpCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.tensorKernel_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorKernel_apply

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.tensorKernel_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorKernel_mul

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.star_tensorKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_tensorKernel

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.memLp_continuousMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_continuousMap

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.kernelOp_tensorKernel_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelOp_tensorKernel_apply

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.isCompactOperator_kernelOp_tensorKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_kernelOp_tensorKernel

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.tensorKernel_mem_tensorSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorKernel_mem_tensorSpan

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.tensorKernel_mul_mem_tensorSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorKernel_mul_mem_tensorSpan

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.mul_mem_tensorSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_mem_tensorSpan

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.star_mem_tensorSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms star_mem_tensorSpan

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.tensorStarSubalgebra_separatesPoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tensorStarSubalgebra_separatesPoints

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.isCompactOperator_kernelOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_kernelOp

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.norm_sq_Lp_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_Lp_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.kernelOpRaw_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernelOpRaw_eq_inner

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.norm_sq_kernelRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_kernelRow

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.continuous_rowNormSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_rowNormSq

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.hsNormSq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsNormSq_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.sum_norm_sq_kernelOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_kernelOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.finiteDimensional_eigenspace_of_isCompactOperator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finiteDimensional_eigenspace_of_isCompactOperator

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.inner_eq_zero_of_isometry_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_zero_of_isometry_eigen

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.continuous_comp_S2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_comp_S2

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.farFieldOp3D_eq_kernelOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_eq_kernelOp

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.isCompactOperator_farFieldOp3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_farFieldOp3D

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.isCompactOperator_scatteringMatrix3D_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_scatteringMatrix3D_sub_one

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.farFieldOp3D_hasEigenvalue_iff_mem_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_hasEigenvalue_iff_mem_spectrum

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.finiteDimensional_eigenspace_farFieldOp3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finiteDimensional_eigenspace_farFieldOp3D

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.eigenspace_scatteringMatrix3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenspace_scatteringMatrix3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.scatteringMatrix3D_hasEigenvalue_iff_mem_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_hasEigenvalue_iff_mem_spectrum

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.finiteDimensional_eigenspace_scatteringMatrix3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finiteDimensional_eigenspace_scatteringMatrix3D

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.sum_norm_sq_farFieldOp3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_farFieldOp3D_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.hsNormSq_farFieldKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hsNormSq_farFieldKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.sum_norm_sq_eigenvalues_farFieldOp3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_eigenvalues_farFieldOp3D_le

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.summable_eigenvalues_farFieldOp3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_eigenvalues_farFieldOp3D

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.scatteringMatrix3D_inner_eq_zero_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_inner_eq_zero_of_lossless

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.farFieldOp3D_inner_eq_zero_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_inner_eq_zero_of_lossless

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.exp_two_mul_I_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_two_mul_I_sub_one

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.scatteringMatrix3D_eigenvalue_eq_exp_phaseShift_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringMatrix3D_eigenvalue_eq_exp_phaseShift_of_lossless

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.farFieldOp3D_eigenvalue_phaseShift_of_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOp3D_eigenvalue_phaseShift_of_lossless

/--
info: 'MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND.dispatch_phaseShift_normalisation_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispatch_phaseShift_normalisation_ne

end MathlibExtTest.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND
