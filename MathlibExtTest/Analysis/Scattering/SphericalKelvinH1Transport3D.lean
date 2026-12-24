/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D

/-! Axiom guards for `SphericalKelvinH1Transport3D`: every theorem and the transport maps use only
`propext`, `Classical.choice` and `Quot.sound`. -/

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulJet_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulJet_smul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.gradVec_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.gradVec_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_comp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_comp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_mulJet_le_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_mulJet_le_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulJet_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulJet_add

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.memLp_comp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.memLp_comp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_of_eventually_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_of_eventually_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.gradVec_comp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.gradVec_comp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.preimage

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.measurable_mulJet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.measurable_mulJet

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.pullJet_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.pullJet_smul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulH1_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulH1_val

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.piolaField_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.piolaField_support

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.clm_apply_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.clm_apply_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_jac

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.measurableSet_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.measurableSet_preimage

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kel_grad_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kel_grad_cancel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_add

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_pullJet_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_pullJet_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_mulAmb_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_mulAmb_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.memLp_compFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.memLp_compFun

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.comp_kelvin_eventually_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.comp_kelvin_eventually_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_mem_H1Dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_mem_H1Dom

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.jac_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.jac_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.isDomTest_kel_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.isDomTest_kel_mul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvin_preimage_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvin_preimage_preimage

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_piolaWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_piolaWeight

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.measurable_kelvinD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.measurable_kelvinD

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_smul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_compAmb_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_compAmb_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_mul_comp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_mul_comp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_sq_L2_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_sq_L2_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1_kelvinH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1_kelvinH1

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.pushJet_ibpTestVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.pushJet_ibpTestVec

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.notMem_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.notMem_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.quasiMeasurePreserving_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.quasiMeasurePreserving_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.integral_piola_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.integral_piola_eq

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinD_kelvinD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinD_kelvinD

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.integrable_norm_sq_comp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.integrable_norm_sq_comp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.ne_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.ne_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.inner_compAmb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.inner_compAmb

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.comp_kelvin_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.comp_kelvin_eq_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.volume_kelvin_preimage_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.volume_kelvin_preimage_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulJet_pullJet_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulJet_pullJet_involutive

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_mulJet_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_mulJet_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.piola_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.piola_ae

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_piolaField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiff_piolaField

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_kelvinD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.norm_kelvinD_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.sum_kelvinD_kelvinD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.sum_kelvinD_kelvinD

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulAmb_smul

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.aestronglyMeasurable_compFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.aestronglyMeasurable_compFun

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.jac_mul_jac_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.jac_mul_jac_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.aestronglyMeasurable_comp_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.aestronglyMeasurable_comp_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.memLp_compFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.memLp_compFun

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compH1_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compH1_val

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.inner_mulJet_ibpTestVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.inner_mulJet_ibpTestVec

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.castH1_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.castH1_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.notMem_kelvin_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.notMem_kelvin_preimage

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.KelvinDom.notMem

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.inner_pullJet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.inner_pullJet

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_add

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_mem_H1Dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_mem_H1Dom

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kAmp_eq_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kAmp_eq_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_kelvinD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.contDiffAt_kelvinD

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.pullJet_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.pullJet_add

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.piolaTestLp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.piolaTestLp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1_kelvinH1Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1_kelvinH1Inv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.sq_kAmp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.sq_kAmp_le

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.tsupport_subset_kelvin_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.tsupport_subset_kelvin_image

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.isCompact_kelvin_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.isCompact_kelvin_image

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.memLp_mulFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.memLp_mulFun

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.measurable_pullJet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.measurable_pullJet

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Inv_kelvinH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Inv_kelvinH1

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.ibpTestLpDom_coeFn_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.ibpTestLpDom_coeFn_ae

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.ne_of_mem_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.ne_of_mem_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.ae_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.ae_ne

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Equiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Equiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kel_kelvin_mul_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kel_kelvin_mul_kel

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compAmb_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Inv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.kelvinH1Equiv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.compH1

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.mulH1

/--
info: 'MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.castH1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D.castH1
