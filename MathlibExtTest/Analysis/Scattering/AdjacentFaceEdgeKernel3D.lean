/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D

/-! Axiom checks for `AdjacentFaceEdgeKernel3D` (AH106a P6, edge kernel scaling and swapped-face lift). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_apply

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_swap01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_swap01

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_single

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.gradVec_comp_swap01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.gradVec_comp_swap01

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.lapR_comp_swap01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.lapR_comp_swap01

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_mem_boxSetND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.swap01_mem_boxSetND

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.exists_abs_lapR_liftS_swap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.exists_abs_lapR_liftS_swap_le

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.facePt_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.facePt_add_smul

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.kerN_zero_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.kerN_zero_scale

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.xN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.xN

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.xN_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.xN_add_smul

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.xN_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.xN_edge

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.kerN_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.kerN_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.kerN_xN_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeKernel3D.kerN_xN_scale
