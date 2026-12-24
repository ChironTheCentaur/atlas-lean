/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HalfSpaceKorn3D

/-!
# Axiom Verification for `HalfSpaceKorn3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.continuous_pdv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.continuous_pdv

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.continuous_str' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.continuous_str

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.str_le_strN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.str_le_strN

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.toReal_eLpNorm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.toReal_eLpNorm_sq

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.korn_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.korn_compact

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.isMom_wC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.isMom_wC

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.reflL_ej' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.reflL_ej

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.contDiff_nit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.contDiff_nit

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.pdv_nit_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.pdv_nit_of_mem

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.pdv_nit_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.pdv_nit_of_notMem

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.str_nitsche' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.str_nitsche

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.abs_weight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.abs_weight_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.eLpNorm_str_nit_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.eLpNorm_str_nit_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.contDiff_chiN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.contDiff_chiN

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.hasCompactSupport_chiN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.hasCompactSupport_chiN

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.abs_chiN_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.abs_chiN_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.chiN_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.chiN_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.exists_bound_pdv_chiN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.exists_bound_pdv_chiN

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.pdv_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.pdv_mul

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.norm_fderiv_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.norm_fderiv_le_sum

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.eLpNorm_fderiv_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.eLpNorm_fderiv_le_sum

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.eLpNorm_pdv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.eLpNorm_pdv_le

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.korn_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.korn_L2

/-- info: 'MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.korn_halfSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HalfSpaceKorn3D.korn_halfSpace
