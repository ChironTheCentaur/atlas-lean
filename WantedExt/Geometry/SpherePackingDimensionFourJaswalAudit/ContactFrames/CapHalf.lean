/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactFrames.CapHalf

-- Moved from MathlibExtTest (which may not import WantedExt); keep that library's options.
set_option linter.mathlibStandardSet false
set_option pp.mvars.anonymous false

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.ContactFrames.CapHalf`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.ContactFrames.cap_half_matrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.ContactFrames.cap_half_matrix

/--
info:
'D4Packing.PackingBounds.frame_of_cap_half'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.frame_of_cap_half

/--
info:
'D4Packing.PackingBounds.frame_range_of_cap_half'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.frame_range_of_cap_half

/--
info:
'D4Packing.PackingBounds.frame_shell_of_cap_half'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.frame_shell_of_cap_half

/--
info:
'D4Packing.PackingBounds.frame_of_norm_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.frame_of_norm_two
