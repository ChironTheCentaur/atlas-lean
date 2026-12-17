/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND

/-!
# Axiom-Hygiene Tests for `PassiveDampedNonResonance3DND`

Verifies that every theorem of the passive damped non-resonance module (last four files rewired)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PassiveDampedNonResonance3DND

open MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.ae_re_inner_fourier_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_re_inner_fourier_smul_eq

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.re_inner_smul_dampedHelmholtzFourierOp3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_smul_dampedHelmholtzFourierOp3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.eq_zero_of_re_inner_smul_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_re_inner_smul_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.re_inner_smul_nonpos_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_smul_nonpos_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.ae_norm_indicator_LInfR3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_indicator_LInfR3_le

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.dampedHelmholtzL2ToLInfOp_ae_eq_fourierOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtzL2ToLInfOp_ae_eq_fourierOp

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.eq_zero_of_dampedHelmholtzVolumeBilin3D_apply_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_dampedHelmholtzVolumeBilin3D_apply_eq

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.dampedPotOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedPotOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.dampedHelmholtzVolumeBilin3D_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtzVolumeBilin3D_eq_comp

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.aestronglyMeasurable_dampedKernelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_dampedKernelFun

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.memLp_dampedKernelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_dampedKernelFun

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.mulOp_comp_dampedPotOp_eq_hsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_comp_dampedPotOp_eq_hsOp

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzVolumeBilin3D_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampedHelmholtzVolumeBilin3D_iff

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.isUnit_one_sub_dampedHelmholtzFreqScaledSystem3D_G_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampedHelmholtzFreqScaledSystem3D_G_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.exists_distortedBorn_leftInv_dampedHelmholtz3D_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_distortedBorn_leftInv_dampedHelmholtz3D_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.dampedHelmholtz3D_passive_oracleFree_beyondBorn_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz3D_passive_oracleFree_beyondBorn_continuation

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.isUnit_one_sub_dampedAbsorptionVolumeBilin3D_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampedAbsorptionVolumeBilin3D_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.isUnit_one_sub_dampedAbsorptionVolumeBilin3D_self_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampedAbsorptionVolumeBilin3D_self_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.isUnit_one_sub_dampingAnnealingSystem3D_G_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampingAnnealingSystem3D_G_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.isUnit_one_sub_dampedPhysicalFreqScaledSystem3D_G_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_dampedPhysicalFreqScaledSystem3D_G_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.multiDetector_dampedHelmholtz3D_passive_nonResonance_leftInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiDetector_dampedHelmholtz3D_passive_nonResonance_leftInv

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.memLp_contrast_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_contrast_mul

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.dampedGreen3D_neg_I_mul_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedGreen3D_neg_I_mul_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.dampedHelmholtzAlpha_eq_neg_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtzAlpha_eq_neg_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.lsOp_ae_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsOp_ae_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_mem_lsResonanceSet_of_passive_real

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.neg_I_mul_sq_mul_dampedHelmholtzSymbol_re_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_I_mul_sq_mul_dampedHelmholtzSymbol_re_pos

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive_quadrant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_mem_lsResonanceSet_of_passive_quadrant

/--
info: 'MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND.not_mem_lsResonanceSet_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_mem_lsResonanceSet_of_passive

end MathlibExtTest.Analysis.Scattering.PassiveDampedNonResonance3DND
