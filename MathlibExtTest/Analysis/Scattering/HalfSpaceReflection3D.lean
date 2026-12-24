/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HalfSpaceReflection3D

/-!
# Axiom Verification for `HalfSpaceReflection3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.reflL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.reflL_apply

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_eq

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.hasFDerivAt_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.hasFDerivAt_refl

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_refl

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_apply_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_apply_self

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_apply_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_apply_ne

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_of_eq

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.reflL_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.reflL_det

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.norm_reflL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.norm_reflL_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.isClosed_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.isClosed_side

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.measurableSet_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.measurableSet_side

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_mem_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.refl_mem_side

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.map_refl_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.map_refl_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_comp_refl_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_comp_refl_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.frontier_side_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.frontier_side_subset

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.continuous_indicator_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.continuous_indicator_side

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.hasFDerivAt_indicator_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.hasFDerivAt_indicator_side

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_indicator_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_indicator_side

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_rsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_rsum

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.hasFDerivAt_rsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.hasFDerivAt_rsum

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.fderiv_rsum_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.fderiv_rsum_apply

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.extR_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.extR_eq

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.jet_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.jet_match

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_extR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.contDiff_extR

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.fderiv_extR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.fderiv_extR

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.extR_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.extR_of_mem

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.extR_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.extR_of_notMem

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.wtot_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.wtot_ne_top

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_le_add_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_le_add_compl

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_extR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_extR_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_smul_comp_reflL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_smul_comp_reflL_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_sum_four_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_sum_four_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_fderiv_extR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.eLpNorm_fderiv_extR_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.isMom_wN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.isMom_wN

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.isMom_wNn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceReflection3D.isMom_wNn
