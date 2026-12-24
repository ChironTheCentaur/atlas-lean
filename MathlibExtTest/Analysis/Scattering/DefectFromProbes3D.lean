/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DefectFromProbes3D

/-!
# Axiom Verification for `DefectFromProbes3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.defect_eq_gdef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.defect_eq_gdef

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.gaugeSym_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.gaugeSym_symm

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.gdef_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.gdef_symm

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.sum_gdef_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.sum_gdef_mul

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.sum_probe_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.sum_probe_eq

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.norm_gdef_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.norm_gdef_le

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.single_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.single_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.one_add_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.one_add_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.summable_one_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.summable_one_add

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.integrable_mul_ser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.integrable_mul_ser

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.maj_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.maj_scale

/-- info: 'MathlibExt.Analysis.Scattering.DefectFromProbes3D.enorm_pair_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.DefectFromProbes3D.enorm_pair_sub_le
