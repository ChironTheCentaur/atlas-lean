/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyHEquationResidual3D

open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.faceMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.faceTail_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faceTail_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.tendsto_faceTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_faceTail

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.integrableOn_faceK_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_faceK_mul

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.exp_le_exp_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_le_exp_two

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.integrable_truncIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_truncIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.wavePair_truncTransfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wavePair_truncTransfer

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.hSol_truncTransfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hSol_truncTransfer

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.novikovResidual_novikovDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovResidual_novikovDefect

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.inner_cgoPlaneWaveL2_faceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoPlaneWaveL2_faceVec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_faceTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceTerm_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.aestronglyMeasurable_faceTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_faceTerm

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_hSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hSol_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.inner_novikovDefect_truncTransfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_novikovDefect_truncTransfer

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_inner_mul_hSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_mul_hSol_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_inner_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.integrable_faceTerm_hSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_faceTerm_hSol

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.integrableOn_faceTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_faceTerm

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_setIntegral_faceTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_setIntegral_faceTerm_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_faceTerm_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faceTerm_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.inner_novikovDefect_truncTransfer_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_novikovDefect_truncTransfer_split

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_novikovDefect_truncTransfer_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_novikovDefect_truncTransfer_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.hSol_truncTransfer_sub_of_truncHEquation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hSol_truncTransfer_sub_of_truncHEquation

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_hSol_truncTransfer_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hSol_truncTransfer_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D.norm_cgoTransform_sub_le_of_truncHEquation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoTransform_sub_le_of_truncHEquation

end MathlibExtTest.Analysis.Scattering.NoisyHEquationResidual3D
