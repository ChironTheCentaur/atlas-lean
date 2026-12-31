/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.Lattice.Shell.Table

-- Moved from MathlibExtTest (which may not import WantedExt); keep that library's options.
set_option linter.mathlibStandardSet false
set_option pp.mvars.anonymous false

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.Lattice.Shell.Table`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PackingBounds.D4_shell_range'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4_shell_range

/--
info:
'D4Packing.PackingBounds.D4short_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4short_injective

/--
info:
'D4Packing.PackingBounds.D4_shell_card'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4_shell_card
