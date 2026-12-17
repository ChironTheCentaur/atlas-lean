/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND

/-!
# Axiom-Hygiene Tests for `ForwardFieldGenericFrequencyL23DND`

Verifies that every theorem of the generic-frequency (non-passive) forward-field and
plane-wave uniqueness module depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND

open MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.aestronglyMeasurable_leftBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_leftBase

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.norm_leftBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_leftBase

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.memLp_leftBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_leftBase

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.ae_prod_norm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_prod_norm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.memLp_leftRadialFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_leftRadialFun

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.norm_le_of_ae_eq_leftRadial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_ae_eq_leftRadial

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.norm_genKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_genKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.genKernel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genKernel_zero

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.norm_genKernel_taylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_genKernel_taylor_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.hasDerivAt_genKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_genKernel

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.differentiable_genKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_genKernel

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.leftRadialFun_lsPhase_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leftRadialFun_lsPhase_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.genKernel_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genKernel_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.isCompactOperator_genOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_genOp

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.genOp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genOp_zero

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.norm_genOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_genOp_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.differentiable_genOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_genOp

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.genOp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genOp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.isUnit_one_sub_helmholtzVolumeBilin_iff_genOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_iff_genOp

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.eventually_not_mem_genResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_not_mem_genResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.isClosed_genResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_genResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.finite_genResonanceSet_inter_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_genResonanceSet_inter_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.countable_genResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_genResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.realResonanceSet_eq_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realResonanceSet_eq_preimage

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.countable_realResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_realResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.isClosed_realResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_realResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.finite_realResonanceSet_inter_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_realResonanceSet_inter_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_of_small

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.isUnit_of_not_mem_realResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_of_not_mem_realResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.existsUnique_lippmannSchwinger_of_not_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_lippmannSchwinger_of_not_mem

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_not_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtz3DSystem_G_of_not_mem

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.realResonanceSet_inter_Ioi_eq_empty_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realResonanceSet_inter_Ioi_eq_empty_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_generic_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_generic_L2

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_of_uncountable_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_of_uncountable_L2

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_of_Ioo_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_of_Ioo_L2

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND.planeWave_farField_uniqueness_of_small_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_of_small_L2

end MathlibExtTest.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
