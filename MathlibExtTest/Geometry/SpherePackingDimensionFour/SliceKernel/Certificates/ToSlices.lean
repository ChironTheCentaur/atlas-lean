/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Certificates.ToSlices

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Certificates.ToSlices`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.SlicePolynomials.inner_eq_dot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.inner_eq_dot

/--
info:
'D4Packing.SlicePolynomials.dot_crd_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.dot_crd_self

/--
info:
'D4Packing.SlicePolynomials.kernelStep_of_match'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.kernelStep_of_match
