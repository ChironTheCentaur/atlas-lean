/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D

/-!
# Subwavelength high-contrast Minnaert resonances (capacitance-matrix model): API checks

Confirms every theorem of `MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D` depends only on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D

open MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.symCap_posDef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symCap_posDef

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.charpoly_genCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_genCap

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.capEig_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capEig_pos

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.charpoly_genCap_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms charpoly_genCap_eq_prod

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.det_symCap_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_symCap_sub

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.volMat_mul_symCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volMat_mul_symCap

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.det_sub_smul_volMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_sub_smul_volMat

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.genEig_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genEig_pos

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.genCap_mulVec_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genCap_mulVec_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.exists_genEig_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_genEig_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.isUnit_sub_smul_volMat_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_sub_smul_volMat_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.existsUnique_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_forced

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.prod_vol_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_vol_eq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.minnaertFreq_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minnaertFreq_pos

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.minnaertFreq_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minnaertFreq_sq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.minnaertFreq_eq_sqrt_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minnaertFreq_eq_sqrt_mul

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.tendsto_minnaertFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_minnaertFreq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.resonance_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resonance_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.singleCap_posDef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singleCap_posDef

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.capEig_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capEig_single

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.minnaertFreq_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minnaertFreq_single

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.sphereCap_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereCap_pos

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.ballVol_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballVol_pos

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.minnaertFreq_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minnaertFreq_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.minnaert_classical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minnaert_classical

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.radius_eq_of_minnaertFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radius_eq_of_minnaertFreq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.vol_eq_of_minnaertFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vol_eq_of_minnaertFreq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.farChar_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farChar_apply

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.farChar_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farChar_injective

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.measureFarField_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measureFarField_injective

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.monopoleFarField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monopoleFarField_eq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.monopoleMeasure_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monopoleMeasure_apply

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.monopoleFarField_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monopoleFarField_zero

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.monopole_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monopole_unique

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.continuous_phaseProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_phaseProfile

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.phaseProfile_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseProfile_zero

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.norm_sub_smul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_smul_sq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.norm_smul_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.norm_smul_sub_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_sub_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.tendsto_norm_smul_sub_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_norm_smul_sub_sub

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.tendsto_div_norm_smul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_div_norm_smul_sub

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.smul_monopoleGreen_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_monopoleGreen_eq

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.tendsto_monopoleField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_monopoleField

/--
info: 'MathlibExt.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D.subwavelengthHighContrastMinnaertResonance3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subwavelengthHighContrastMinnaertResonance3D

end MathlibExtTest.Analysis.Scattering.SubwavelengthHighContrastMinnaertResonance3D
