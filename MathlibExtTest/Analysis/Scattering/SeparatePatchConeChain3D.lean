/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D

/-! Axiom checks for `SeparatePatchConeChain3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.abs_le_of_cone_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.abs_le_of_cone_chain

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.coneM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.coneM

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.coneM_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.coneM_pos

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.sq_integral_le_coneM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.sq_integral_le_coneM

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.unitVol_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchConeChain3D.unitVol_pos
