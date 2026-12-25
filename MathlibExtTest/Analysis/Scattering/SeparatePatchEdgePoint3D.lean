/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D

/-! Axiom checks for `SeparatePatchEdgePoint3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.abs_coord_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.abs_coord_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.abs_le_at_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.abs_le_at_edge

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.closedBall_subset_edgeBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.closedBall_subset_edgeBox

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.coord_mem_uIcc_seg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.coord_mem_uIcc_seg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.edgeBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.edgeBound

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.edgeBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.edgeBox

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.edgeSteps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.edgeSteps

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.isOpen_edgeBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgePoint3D.isOpen_edgeBox
