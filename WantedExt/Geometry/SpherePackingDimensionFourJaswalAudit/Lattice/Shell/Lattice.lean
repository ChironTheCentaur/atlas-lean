/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.Lattice.Shell.Lattice

-- Moved from MathlibExtTest (which may not import WantedExt); keep that library's options.
set_option linter.mathlibStandardSet false
set_option pp.mvars.anonymous false

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.Lattice.Shell.Lattice`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PackingBounds.D4_coordinates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4_coordinates

/--
info:
'D4Packing.PackingBounds.D4scale_norm_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4scale_norm_sq

/--
info:
'D4Packing.PackingBounds.D4_parity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4_parity

/--
info:
'D4Packing.PackingBounds.D4Root_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4Root_iff

/--
info:
'D4Packing.PackingBounds.D4_shell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4_shell

/--
info:
'D4Packing.PackingBounds.D4_shell_span'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.D4_shell_span
