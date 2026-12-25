/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FaceNormalBound3D

/-! Axiom checks for `FaceNormalBound3D` (AH106a P4b-1). -/

open MathlibExt.Analysis.Scattering.FaceNormalBound3D

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.faceRate_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.faceRate_pos

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.expSum_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.expSum_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.faceNormalConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.faceNormalConst_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_tsum_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_tsum_le_of_le

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_eig_mul_coeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_eig_mul_coeff_le

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_slabFaceNormal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_slabFaceNormal_le

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_pairing_sep_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_pairing_sep_le

/-- info: 'MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_pairing_sep_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.FaceNormalBound3D.abs_pairing_sep_le_norm
