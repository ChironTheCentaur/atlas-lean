/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D`

Axiom hygiene checks for the Sylvester–Uhlmann CGO products step (second CGO direction,
frame-general Faddeev resolvent, product asymptotics and completeness) in 3D.
-/

namespace MathlibExtTest.Analysis.Scattering.CGOProductsCompleteness3D

open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.evalR_negVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms evalR_negVec

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.cdot_negVec_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdot_negVec_self

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.cdot_cgoVec1Neg_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdot_cgoVec1Neg_self

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.helmholtz_cgoPlaneWave_cgoVec1Neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cgoPlaneWave_cgoVec1Neg

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.cgoPlaneWave_cgoVec1Neg_mul_cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWave_cgoVec1Neg_mul_cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.faddeevEigG_cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevEigG_cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.helmholtz_planeWave_mul_shiftedModeG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_planeWave_mul_shiftedModeG

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.admissible_cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admissible_cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.admissible_cgoVec1Neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admissible_cgoVec1Neg

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.faddeevEigG_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevEigG_im

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.norm_faddeevEigG_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevEigG_ge

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.norm_inv_faddeevEigG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inv_faddeevEigG_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.resolventBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolventBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.faddeevTorusOpG_cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevTorusOpG_cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.norm_faddeevTorusOpG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevTorusOpG_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.faddeevTorusOpG_repr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevTorusOpG_repr

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.norm_cgoIterOpG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoIterOpG_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.norm_cgoIterOpG_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoIterOpG_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.cgoRemainderG_cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRemainderG_cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.cgoRemainderG_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRemainderG_solves

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.norm_cgoRemainderG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoRemainderG_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.integral_norm_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.integral_norm_mul_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_mul_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.integrable_and_norm_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_and_norm_integral_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.norm_cgoProductPairing_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoProductPairing_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.tendsto_div_two_pi_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_div_two_pi_mul_sub

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.tendsto_cgoProductPairing_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgoProductPairing_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.eq_zero_of_cgoProducts_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_cgoProducts_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D.eq_of_cgoProducts_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_cgoProducts_orthogonal

end MathlibExtTest.Analysis.Scattering.CGOProductsCompleteness3D
