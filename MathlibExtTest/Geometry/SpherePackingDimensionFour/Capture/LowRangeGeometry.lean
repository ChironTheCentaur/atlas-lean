/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.LowRangeGeometry

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.LowRangeGeometry`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Capture.Files.complete_int'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.complete_int

/--
info:
'D4Packing.Capture.Files.partner_invol'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.partner_invol

/--
info:
'D4Packing.Capture.Files.partner_ne'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.partner_ne

/--
info:
'D4Packing.Capture.Files.g_maps'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.g_maps

/--
info:
'D4Packing.Capture.Files.g_orth'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.g_orth

/--
info:
'D4Packing.Capture.Files.rho_self'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.rho_self

/--
info:
'D4Packing.Capture.Files.rho_inv'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.rho_inv

/--
info:
'D4Packing.Capture.Files.pi_inv'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.pi_inv
