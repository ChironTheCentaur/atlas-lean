/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND

/-!
# Axiom-Hygiene Tests for `ForwardFieldUniformBandL23DND`

Verifies that every theorem of the uniform resonance-free band module depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ForwardFieldUniformBandL23DND

open MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.lintegral_leftBase_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_leftBase_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.norm_leftBaseLp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_leftBaseLp_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.uniformBandRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformBandRadius_pos

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.sq_mul_lt_one_of_abs_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_lt_one_of_abs_lt

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.realResonanceSet_inter_Ioo_eq_empty_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realResonanceSet_inter_Ioo_eq_empty_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.exists_uniform_resonanceFree_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_resonanceFree_band

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.isUnit_one_sub_genOp_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_genOp_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.genResonanceSet_inter_ball_eq_empty_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genResonanceSet_inter_ball_eq_empty_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.uniformDiscRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformDiscRadius_pos

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_uniform_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_uniform_band

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.continuous_helmholtzVolumeBilin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_helmholtzVolumeBilin

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.isOpen_nonResonant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_nonResonant

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.exists_ball_disjoint_realResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ball_disjoint_realResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND.planeWave_farField_uniqueness_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_near

end MathlibExtTest.Analysis.Scattering.ForwardFieldUniformBandL23DND
