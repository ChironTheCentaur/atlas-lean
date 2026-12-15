/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND

/-!
# Tests for `MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND`

Axiom hygiene and regression checks for Banach-space analyticity, exact Fréchet derivatives,
closed-form Inverse Born Jacobian inversion, and condition-number sharpness in all dimensions
`d ≥ 3`.
-/

namespace MathlibExtTest.Analysis.Scattering.ForwardMapAnalyticityFrechetND

open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.analyticAt_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms analyticAt_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.contDiffAt_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.hasFDerivAt_totalField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_totalField

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.hasFDerivAt_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.norm_forwardMap_taylor_remainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_forwardMap_taylor_remainder_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.hasFDerivAt_invBornSum_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_invBornSum_zero

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.fderiv_invBornSum_comp_forwardMap_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_invBornSum_comp_forwardMap_zero

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.forwardMapDeriv_left_invertible_near_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forwardMapDeriv_left_invertible_near_zero

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.multiAngle_helmholtz3D_analyticity_and_jacobian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_analyticity_and_jacobian

/--
info: 'MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND.forwardMap_analyticity_frechet_condition_dichotomy_capstone_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forwardMap_analyticity_frechet_condition_dichotomy_capstone_ND

end MathlibExtTest.Analysis.Scattering.ForwardMapAnalyticityFrechetND
