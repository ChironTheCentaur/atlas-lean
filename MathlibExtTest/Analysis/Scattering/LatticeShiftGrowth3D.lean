/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D

/-!
# Axiom Verification for `LatticeShiftGrowth3D` (AH79B rung 6)
-/

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.volume_annulus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.volume_annulus_le

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.volume_shell_le_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.volume_shell_le_sharp

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.volume_Bad_le_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.volume_Bad_le_sharp

/-- info: 'MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.exists_shift_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LatticeShiftGrowth3D.exists_shift_growth
