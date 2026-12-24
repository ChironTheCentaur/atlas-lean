/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D

/-!
# Axiom Verification for `ScalarGaugeSplit3D` (AH79B rung 6)
-/

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.fourier_sub_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.fourier_sub_apply

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.tendsto_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.tendsto_fourier

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.scl_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.scl_sub

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.eLpNorm_le_of_fourier_eq_scl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.eLpNorm_le_of_fourier_eq_scl

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.scalarGaugeSym_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.scalarGaugeSym_moll

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.exists_scalar_part_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.exists_scalar_part_L2

/-- info: 'MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.exists_gauge_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ScalarGaugeSplit3D.exists_gauge_split
