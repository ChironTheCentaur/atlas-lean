/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D

/-!
# Axiom Verification for `IsotropicGaugeScalar3D` (AH79B rung 6)
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.exists_bound_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.exists_bound_cube

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.eLpNorm_mul_le_of_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.eLpNorm_mul_le_of_cube

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.eLpNorm_toE9_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.eLpNorm_toE9_le_sum

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.eN_defect_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.eN_defect_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.gaugeDir_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.gaugeDir_iso

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.pdv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.pdv_sub

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.phi_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.phi_sub

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.exists_potential_seq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.exists_potential_seq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.exists_scalar_mod_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicGaugeScalar3D.exists_scalar_mod_gauge
