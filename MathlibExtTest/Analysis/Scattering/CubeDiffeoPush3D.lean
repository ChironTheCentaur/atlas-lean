/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeDiffeoPush3D

/-!
# Axiom Verification for `CubeDiffeoPush3D` (AH79B rung 7)
-/

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.fix_G' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.fix_G

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.differentiable_F' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.differentiable_F

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.mem_K_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.mem_K_iff

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_apply

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.contDiff_jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.contDiff_jac

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.continuous_jac

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.clmToMat_id'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.clmToMat_id'

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_symm_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_symm_mul

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_mul_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_mul_symm

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.det_jac_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.det_jac_ne

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.jac_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_apply

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_F' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_F

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.pushforwardMatAt_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.pushforwardMatAt_comp

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_symm_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_symm_push

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_push_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_push_symm

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_of_not_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_of_not_mem

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.isGaugeField_pushField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.isGaugeField_pushField

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.hasDerivAt_det3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.hasDerivAt_det3

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.deriv_push_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.deriv_push_curve

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.gaugeDir_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.gaugeDir_algebra

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.hasDerivAt_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.hasDerivAt_line

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.gaugeJac_pushField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.gaugeJac_pushField

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_gaugeDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.push_gaugeDir

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.contDiff_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.contDiff_push

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_lipschitz_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_lipschitz_push

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_bound_jac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_bound_jac

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_bound_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_bound_det

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.sum_sq_mulVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.sum_sq_mulVec_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.dotProduct_pushforwardMatAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.dotProduct_pushforwardMatAt

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.isSymm_pushforwardMatAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.isSymm_pushforwardMatAt

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_elliptic_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.exists_elliptic_push
