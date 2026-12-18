/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyHEquationInverseBound3D

open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_negVec_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_negVec_im

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.ofReal_pow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_pow_half

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.eLpNorm_comp_boxToTorus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_comp_boxToTorus_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.aestronglyMeasurable_torusLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_torusLift

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.eLpNorm_torusLift_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_torusLift_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.ae_norm_faddeevSrcFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_faddeevSrcFun_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.eLpNorm_faddeevSrc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_faddeevSrc_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.faddeevSrc_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevSrc_add

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.faddeevQ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevQ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.faddeevQ_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevQ_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.one_le_invConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_invConst

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_sub_le_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_contraction

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_sub_cgoWaveR_le_of_faddeev_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_cgoWaveR_le_of_faddeev_residual

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.novikovResidual_zero_of_novikovEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms novikovResidual_zero_of_novikovEq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_physTotal_sub_le_of_novikov_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotal_sub_le_of_novikov_residual

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_physTotal_sub_physTotal_le_of_novikov_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotal_sub_physTotal_le_of_novikov_residual

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_pairCLM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pairCLM_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_wavePair_sub_le_of_novikov_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_wavePair_sub_le_of_novikov_residual

/--
info: 'MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D.norm_cgoTransform_sub_le_of_novikov_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoTransform_sub_le_of_novikov_residual

end MathlibExtTest.Analysis.Scattering.NoisyHEquationInverseBound3D
