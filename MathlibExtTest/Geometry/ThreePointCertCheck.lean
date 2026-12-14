/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ThreePointCertCheck

/-!
# Three-point certificate checker: API and soundness checks

Checks the rounded-`LDLᵀ` PSD checker (`psdZ`), arbitrary-basis univariate Gram checks
(`checkRayBasisEq`, `checkIntervalBasisEq`), sparse integer trivariate arithmetic (`P3Z`),
and the axiom footprint of `ThreePointData.threePointCert4_of_checks`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.ThreePointCertCheck

open MathlibExt.Geometry.ThreePointCertCheck

example : PSDForm (castQ [[2, 1], [2]]) :=
  psdZ_castQ_sound (m := 4) (W := [(2, [2, 1]), (1, [2])]) (by decide +kernel)

example : UniList.checkRayBasisEq [1, 0, 1] [[1], [0, 1]] [[1, 0], [1]] [] = true := by
  decide +kernel

example : UniList.checkIntervalBasisEq [1, 0] (UniList.chebIntervalBasis 1) [[1]] [[1]] = true := by
  decide +kernel

example : isZeroZ (mergeZ [((1, 0, 0), 3)] (scaleZ (-1) [((1, 0, 0), 3)])) = true := by
  decide +kernel

/--
info: 'MathlibExt.Geometry.ThreePointCertCheck.psdZ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms psdZ_sound

/--
info: 'MathlibExt.Geometry.ThreePointCertCheck.ThreePointData.threePointCert4_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ThreePointData.threePointCert4_of_checks

end MathlibExtTest.Geometry.ThreePointCertCheck
