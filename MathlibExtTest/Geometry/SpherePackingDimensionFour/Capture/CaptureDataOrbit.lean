/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.CaptureDataOrbit

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.CaptureDataOrbit`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Capture.Files.capB_rows_of_or'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.capB_rows_of_or

/--
info:
'D4Packing.Capture.Files.prop_capture_of_data_or'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.prop_capture_of_data_or

/--
info:
'D4Packing.Capture.Files.prop_capture_of_data_or_inl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.prop_capture_of_data_or_inl
