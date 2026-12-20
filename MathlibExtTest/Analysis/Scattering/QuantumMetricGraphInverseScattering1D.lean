/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D

/-!
# Inverse Scattering on Quantum Star Graphs: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D` and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.QuantumMetricGraphInverseScattering1D

open MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_apply

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_transpose

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_injective

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.unitaryCond_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitaryCond_scalar

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_conjTranspose_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_conjTranspose_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_mul_conjTranspose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_mul_conjTranspose

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_mulVec_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_mulVec_const

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_mulVec_of_sum_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_mulVec_of_sum_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.UnitaryCond.div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnitaryCond.div

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.hasDerivAt_cexp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cexp_mul

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.hasDerivAt_leadWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_leadWave

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.hasDerivAt_leadWaveDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_leadWaveDeriv

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.leadWave_deriv_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leadWave_deriv_deriv

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.leadWave_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leadWave_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.deriv_leadWave_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_leadWave_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.hasDerivAt_edgeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_edgeWave

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.hasDerivAt_edgeWaveDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_edgeWaveDeriv

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.edgeWave_deriv_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms edgeWave_deriv_deriv

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.edgeWave_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms edgeWave_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.deriv_edgeWave_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_edgeWave_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.edgeWave_apply_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms edgeWave_apply_real

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.deltaDen_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deltaDen_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.pendantDen_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pendantDen_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.sum_column_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_column_aux

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.sum_deriv_leadWave_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_deriv_leadWave_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isDeltaScattering_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDeltaScattering_iff

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isKirchhoffScattering_iff_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isKirchhoffScattering_iff_delta

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.deltaCoef_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deltaCoef_zero

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isKirchhoffScattering_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isKirchhoffScattering_iff

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isKirchhoffScattering_iff_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isKirchhoffScattering_iff_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_kirchhoff_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_kirchhoff_sq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isPendantScattering_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPendantScattering_iff

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.deltaCoef_unitaryCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deltaCoef_unitaryCond

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.pendantCoef_unitaryCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pendantCoef_unitaryCond

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.vertexS_isUnitarySymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexS_isUnitarySymmetric

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isDeltaScattering_isUnitarySymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isDeltaScattering_isUnitarySymmetric

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isKirchhoffScattering_isUnitarySymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isKirchhoffScattering_isUnitarySymmetric

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isPendantScattering_isUnitarySymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPendantScattering_isUnitarySymmetric

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.delta_strength_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms delta_strength_eq

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.delta_strength_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms delta_strength_unique

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.pendantCoef_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pendantCoef_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.pendantCoef_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pendantCoef_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.pendantCoef_eq_of_isPendantScattering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pendantCoef_eq_of_isPendantScattering

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.pendant_length_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pendant_length_unique

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.isPendantScattering_add_pi_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPendantScattering_add_pi_div

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.pendant_length_unique_allK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pendant_length_unique_allK

/--
info: 'MathlibExt.Analysis.Scattering.QuantumMetricGraphInverseScattering1D.quantumMetricGraphInverseScattering1D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quantumMetricGraphInverseScattering1D

end MathlibExtTest.Analysis.Scattering.QuantumMetricGraphInverseScattering1D
