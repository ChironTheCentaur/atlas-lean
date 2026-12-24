/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D

/-!
# Axiom Verification for `LatticeShiftSymbol3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.exists_shift_of_volume_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.exists_shift_of_volume_lt_one

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.volume_sq_sub_lt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.volume_sq_sub_lt_le

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.volume_shell_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.volume_shell_le

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.isOpen_Bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.isOpen_Bad

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.volume_Bad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.volume_Bad_le

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.exists_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftSymbol3D.exists_shift
