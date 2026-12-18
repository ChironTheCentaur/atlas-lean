/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Files
meta import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Files

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Files`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; the four file literals have the byte sizes of the package's `data/slices` files. -/

/--
info:
'D4Packing.Capture.Files.prop_slices_vcert_of_files'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.prop_slices_vcert_of_files

#guard D4Packing.Capture.Files.fileProg.utf8ByteSize = 3529507

#guard D4Packing.Capture.Files.fileCertLo.utf8ByteSize = 12725557

#guard D4Packing.Capture.Files.fileCertHi.utf8ByteSize = 13107304

#guard D4Packing.Capture.Files.fileCertTop.utf8ByteSize = 13444945
