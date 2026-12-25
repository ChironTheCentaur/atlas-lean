/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D

/-! Axiom checks for `SeparatePatchEdgeDiff3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.abs_edgeCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.abs_edgeCut_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.closedBall_subset_edgeN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.closedBall_subset_edgeN

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.coeFn_h1ValLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.coeFn_h1ValLp

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.contDiff_edgeCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.contDiff_edgeCut

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeCut

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeCut_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeCut_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeIn

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeKD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeKD

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeMs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeMs

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeMs_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeMs_mono

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeN_eq_edgeBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeN_eq_edgeBox

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeUB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeUB

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeUB_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeUB_mono

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeUB_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.edgeUB_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.exists_edge_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.exists_edge_diff

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.exists_edge_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.exists_edge_rep

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.integral_val0_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.integral_val0_sq

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.memLp_val0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.memLp_val0

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.mem_box_of_reflO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.mem_box_of_reflO

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.mem_box_of_reflO_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.mem_box_of_reflO_refl

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.setIntegral_sq_le_of_oddRefl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.setIntegral_sq_le_of_oddRefl

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.tsupport_edgeCut_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeDiff3D.tsupport_edgeCut_subset
