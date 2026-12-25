/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D

/-! Axiom checks for `SeparatePatchEdgeGapCore3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.abs_face_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.abs_face_integral_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.bp_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.bp_coord

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.bumpTest_ne_zero_imp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.bumpTest_ne_zero_imp

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.edgeIn_subset_edgeN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.edgeIn_subset_edgeN

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.edge_gap_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.edge_gap_core

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.qSw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapCore3D.qSw
