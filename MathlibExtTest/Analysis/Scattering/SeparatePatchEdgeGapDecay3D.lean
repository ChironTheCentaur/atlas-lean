/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D

/-! Axiom checks for `SeparatePatchEdgeGapDecay3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.PolyBd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.PolyBd

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.PolyBd.exists_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.PolyBd.exists_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.adjacent_face_calderon_loglog_stability_anywhere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.adjacent_face_calderon_loglog_stability_anywhere

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.bfB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.bfB

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.boxNorm_sepOut_bump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.boxNorm_sepOut_bump_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.chiM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.chiM

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.edgeB0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.edgeB0

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.edgeBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.edgeBound_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.edgeGapDecay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.edgeGapDecay

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.kdT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.kdT

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.norm_h1ValLp_embH1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.norm_h1ValLp_embH1_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.norm_h1ValLp_sepIn_thin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.norm_h1ValLp_sepIn_thin_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.patch_vanishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.patch_vanishes

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_add

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_cmul_t' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_cmul_t

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_cmul_tinv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_cmul_tinv

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_congr

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_const

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_id

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_inv

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_kdT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_kdT

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_max

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_mul

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_of_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_of_abs_le

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_pow

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_qT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_qT

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_rT_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_rT_inv

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.polyBd_sqrt

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.qT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.qT

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.rT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.rT

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.rpow_neg_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchEdgeGapDecay3D.rpow_neg_mono
