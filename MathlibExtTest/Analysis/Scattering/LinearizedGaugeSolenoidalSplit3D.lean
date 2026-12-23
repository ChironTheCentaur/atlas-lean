/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D

/-!
# Axiom Verification for `LinearizedGaugeSolenoidalSplit3D` (AH79B rung 2c)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D

open MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.IsGaugeSolenoidal.congr_ae_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms IsGaugeSolenoidal.congr_ae_box

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.gaugeDir_eq_zero_of_isGaugeSolenoidal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeDir_eq_zero_of_isGaugeSolenoidal

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.gaugeSolenoidal_split_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeSolenoidal_split_unique

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.h1AnisoBilin_add_mat_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h1AnisoBilin_add_mat_bdd

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.linDtNVanishesAt_add_gaugeDir_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linDtNVanishesAt_add_gaugeDir_iff

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.linDtNVanishesAt_congr_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linDtNVanishesAt_congr_ae

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.linearized_kernel_eq_gauge_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearized_kernel_eq_gauge_of_split

/-- info: 'MathlibExt.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D.solenoidalInjective_of_kernel_eq_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms solenoidalInjective_of_kernel_eq_gauge

end MathlibExtTest.Analysis.Scattering.LinearizedGaugeSolenoidalSplit3D
