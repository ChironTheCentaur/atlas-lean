/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D

/-!
# Birman–Krein phase-shift tomography: API and axiom checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D

open MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.spectralShift_eq_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralShift_eq_count

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.spectralShift_eq_zero_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralShift_eq_zero_of_le

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.spectralShift_eq_zero_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralShift_eq_zero_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.krein_trace_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms krein_trace_formula

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.integral_spectralShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_spectralShift

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.trace_cfc_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_cfc_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.krein_trace_formula_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms krein_trace_formula_matrix

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.integral_spectralShift_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_spectralShift_matrix

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.witness_spectralShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_spectralShift

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.det_sMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_sMatrix

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.sMatrix_mem_unitaryGroup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sMatrix_mem_unitaryGroup

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.sum_channel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_channel

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.det_sMatrix3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_sMatrix3D

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.birmanKrein_partialWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms birmanKrein_partialWave

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.witness_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_det

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.witness_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_shift

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.tendsto_integral_cos_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_cos_mul

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.mul_bornPhaseShift0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_bornPhaseShift0

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.tendsto_mul_bornPhaseShift0_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_mul_bornPhaseShift0_atTop

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.tendsto_bornPhaseShift0_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornPhaseShift0_div

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.hasSum_sin_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_sin_sq

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.hasSum_bornPhaseShift0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_bornPhaseShift0

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.bornPhaseShift0_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornPhaseShift0_const

/--
info: 'MathlibExt.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D.radialMoment_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radialMoment_const

end MathlibExtTest.Analysis.Scattering.BirmanKreinPhaseShiftTomography3D
