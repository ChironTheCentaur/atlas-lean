/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D`

Axiom hygiene checks for the discontinuous jump-interface tomography theorems: every theorem
depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MathlibExtTest.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D

open MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jumpL2_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpL2_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.integrable_jumpContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_jumpContrast

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.memLp_two_jumpContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_jumpContrast

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.fourier_jumpContrast_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_jumpContrast_zero

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_fourier_jumpContrast_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_jumpContrast_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_jumpL2_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_jumpL2_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_fourier_jumpL2_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_jumpL2_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jumpHeight_eq_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpHeight_eq_closedForm

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jumpVolume_eq_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpVolume_eq_closedForm

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_jumpHeight_estimate_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_jumpHeight_estimate_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.bornFarField3D_forward_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField3D_forward_jump

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jumpHeight_of_bornForward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpHeight_of_bornForward

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_jumpHeight_of_bornForward_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_jumpHeight_of_bornForward_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.re_mul_conj_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_mul_conj_self

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.re_mul_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_mul_conj_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.symmDiff_thresholdSet_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symmDiff_thresholdSet_subset

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.volume_symmDiff_thresholdSet_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_symmDiff_thresholdSet_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.volume_symmDiff_threshold_fourierData_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_symmDiff_threshold_fourierData_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jumpBox_eq_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jumpBox_eq_preimage

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.measurableSet_jumpBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_jumpBox

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.volume_jumpBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_jumpBox

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.fourierChar_neg_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierChar_neg_mul

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.setIntegral_Icc_fourierChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_Icc_fourierChar

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.fourier_jumpBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_jumpBox

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_edgeFactor_le_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_edgeFactor_le_length

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_edgeFactor_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_edgeFactor_le_inv

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_edgeFactor_le_edgeBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_edgeFactor_le_edgeBound

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_fourier_jumpBox_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_jumpBox_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_fourier_jumpBox_le_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_jumpBox_le_axis

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_fourier_jumpBox_le_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_jumpBox_le_generic

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_normalProbe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_normalProbe

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_edgeFactor_halfInteger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_edgeFactor_halfInteger

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_fourier_jumpBox_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_jumpBox_normal

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.not_fourier_jumpBox_decay_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_fourier_jumpBox_decay_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.memLp_top_jumpContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_top_jumpContrast

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.contrastExt_jumpLInf_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastExt_jumpLInf_ae

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.fourier_contrastExt_jumpLInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_contrastExt_jumpLInf

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jump_eq_of_ae_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jump_eq_of_ae_eq

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jump_cgo_global_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jump_cgo_global_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.tendsto_cgo_zero_jumpMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgo_zero_jumpMass

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.norm_cgo_zero_sub_jumpMass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgo_zero_sub_jumpMass_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.volume_ne_top_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_ne_top_of_subset

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.jump_cgo_closedForm_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jump_cgo_closedForm_recovery

/--
info: 'MathlibExt.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D.unitCube_jump_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCube_jump_witness

end MathlibExtTest.Analysis.Scattering.DiscontinuousJumpInterfaceTomography3D
