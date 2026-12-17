/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D

/-!
# Joint Source-Contrast Tomography (3D): API and soundness checks

Confirms that every theorem of `MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BilinearSourceContrastJointTomography3D

open MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.sourceMap_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sourceMap_apply

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.norm_G_apply_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_G_apply_lt

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.resolvent_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_eq

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.resolvent_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_unique

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.norm_resolvent_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_resolvent_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.resolvent_u₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_u₀

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.activeField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms activeField_eq

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.passiveField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms passiveField_eq

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.activeData_sub_passiveData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms activeData_sub_passiveData

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.contrast_recovered_from_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_recovered_from_difference

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.passiveData_eq_iff_sub_mem_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms passiveData_eq_iff_sub_mem_ker

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.source_recovered_of_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms source_recovered_of_leftInverse

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.norm_sourceMap_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sourceMap_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.jointNoisyStability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jointNoisyStability

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.K_sourceMap_embedded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms K_sourceMap_embedded

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.isUnit_one_add_of_norm_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_add_of_norm_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.sourceInv_sourceMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sourceInv_sourceMap

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.norm_sourcePert_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sourcePert_le

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.mul_lt_one_sub_of_lt_sharpDataRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_lt_one_sub_of_lt_sharpDataRadius

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.norm_sourcePert_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sourcePert_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.norm_sourceInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sourceInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.jointRecovery_embedded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jointRecovery_embedded

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.jointNoisyStability_embedded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jointNoisyStability_embedded

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.sourceCoeff3D_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sourceCoeff3D_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.helmholtz3D_embP_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_embP_ae

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.helmholtz3D_activeField_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_activeField_ae

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.helmholtz3D_passiveField_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_passiveField_ae

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.helmholtz3D_jointRecovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_jointRecovery

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.norm_spatialProj_comp_spectralProj_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatialProj_comp_spectralProj_empty

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.exists_ne_zero_supportedL2_unitBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_zero_supportedL2_unitBall

/--
info: 'MathlibExt.Analysis.Scattering.BilinearSourceContrastJointTomography3D.helmholtz3D_joint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_joint_witness

end MathlibExtTest.Analysis.Scattering.BilinearSourceContrastJointTomography3D
