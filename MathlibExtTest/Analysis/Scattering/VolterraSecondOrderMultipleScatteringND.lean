/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND

/-!
# Axiom-Hygiene Tests for `VolterraSecondOrderMultipleScatteringND`

Verifies that every theorem of the second-order Volterra multiple-scattering module (Track S,
rung S4) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND

open MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.inverse_one_sub_eq_one_add_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_one_sub_eq_one_add_mul

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.inverse_one_sub_eq_partial_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_one_sub_eq_partial_add

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.norm_inverse_one_sub_sub_partial_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inverse_one_sub_sub_partial_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.norm_inverse_one_sub_sub_second_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inverse_one_sub_sub_second_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_G_apply_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_G_apply_lt

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.totalField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.totalField_eq

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.totalField_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.totalField_unique

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_totalField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_totalField_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.forwardMap_eq_second_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.forwardMap_eq_second_order

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_thirdRemainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_thirdRemainder_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_forwardMap_sub_firstBorn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_forwardMap_sub_firstBorn_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_secondBorn_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_secondBorn_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.secondBorn_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.secondBorn_add_left

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.secondBorn_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.secondBorn_add_right

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.secondBorn_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.secondBorn_smul_left

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.secondBorn_smul_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.secondBorn_smul_right

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.secondBorn_polarization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.secondBorn_polarization

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.firstBorn_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.firstBorn_smul

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.secondBorn_smul_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.secondBorn_smul_diag

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.forwardMap_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.forwardMap_smul_eq

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_thirdRemainder_smul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_thirdRemainder_smul_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.smul_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.smul_bounds

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.richardsonFirst_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.richardsonFirst_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.richardsonSecond_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.richardsonSecond_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_thirdRemainder_pair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_thirdRemainder_pair_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_richardsonFirst_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_richardsonFirst_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_richardsonSecond_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_richardsonSecond_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_noisyRichardsonFirst_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_noisyRichardsonFirst_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.VolterraSystem.norm_noisyRichardsonSecond_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VolterraSystem.norm_noisyRichardsonSecond_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_norm_G_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_norm_G_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_hyp

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.one_sub_mul_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_sub_mul_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_totalField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_totalField

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_firstBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_firstBorn

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_secondBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_secondBorn

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_thirdRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_thirdRemainder

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_firstBorn_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_firstBorn_error

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.norm_one_sub_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_one_sub_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_thirdRemainder_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_thirdRemainder_lower

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.scalarWitness_firstBorn_error_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarWitness_firstBorn_error_lower

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.foldyLax_G_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_G_apply

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.foldyLax_M_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_M_apply

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.foldyLax_firstBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_firstBorn

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.foldyLax_secondBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_secondBorn

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.foldyLax_norm_thirdRemainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_norm_thirdRemainder_le

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.greenMatrix_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenMatrix_transpose

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.foldyLax_green_secondBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms foldyLax_green_secondBorn

/--
info: 'MathlibExt.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND.norm_helmholtzGreen3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3

end MathlibExtTest.Analysis.Scattering.VolterraSecondOrderMultipleScatteringND
