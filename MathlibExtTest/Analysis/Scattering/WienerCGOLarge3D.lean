/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WienerCGOLarge3D

/-!
# Axiom Verification for `WienerCGOLarge3D` (AH79B rung 6)
-/

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGOLarge3D.hasSum_wt_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGOLarge3D.hasSum_wt_mul

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGOLarge3D.norm_ser_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGOLarge3D.norm_ser_le

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGOLarge3D.ser_C2_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGOLarge3D.ser_C2_bound

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGOLarge3D.exists_large_solver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGOLarge3D.exists_large_solver

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGOLarge3D.exists_shifted_unit_wn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGOLarge3D.exists_shifted_unit_wn

/-- info: 'MathlibExt.Analysis.Scattering.WienerCGOLarge3D.exists_cgo_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.WienerCGOLarge3D.exists_cgo_large
