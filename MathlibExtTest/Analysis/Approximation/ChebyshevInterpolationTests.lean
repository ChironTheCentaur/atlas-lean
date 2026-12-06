/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.Approximation.ChebyshevInterpolationWanted

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Approximation.ChebyshevInterpolationTests

open MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

/--
info: 'MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted.norm_chebCoeff_le_of_analytic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_chebCoeff_le_of_analytic

/--
info: 'MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted.norm_sub_chebProj_le_of_analytic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_chebProj_le_of_analytic

/--
info: 'MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted.norm_sub_chebInterp_le_of_analytic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_chebInterp_le_of_analytic

/--
info: 'MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted.exists_equioscillates_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_equioscillates_of_continuousOn

/--
info: 'MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted.abs_sub_chebInterp_le_of_near_best' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sub_chebInterp_le_of_near_best

end MathlibExtTest.Analysis.Approximation.ChebyshevInterpolationTests
