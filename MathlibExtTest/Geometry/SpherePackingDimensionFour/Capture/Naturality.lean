/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Naturality

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Capture.Naturality`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Capture.Files.map_foldl''
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.map_foldl'

/--
info:
'D4Packing.Capture.Files.sosVal_eq'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sosVal_eq

/--
info:
'D4Packing.Capture.Files.SAHom.map_spow'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_spow

/--
info:
'D4Packing.Capture.Files.SAHom.map_mono'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_mono

/--
info:
'D4Packing.Capture.Files.SAHom.map_pev'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_pev

/--
info:
'D4Packing.Capture.Files.SAHom.map_chebPair'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_chebPair

/--
info:
'D4Packing.Capture.Files.SAHom.map_cheb'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_cheb

/--
info:
'D4Packing.Capture.Files.SAHom.map_getD'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_getD

/--
info:
'D4Packing.Capture.Files.SAHom.map_sosQ'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_sosQ

/--
info:
'D4Packing.Capture.Files.SAHom.map_sosVal'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_sosVal

/--
info:
'D4Packing.Capture.Files.SAHom.map_sosFam'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_sosFam

/--
info:
'D4Packing.Capture.Files.SAHom.map_sosPair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_sosPair

/--
info:
'D4Packing.Capture.Files.SAHom.map_ya'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_ya

/--
info:
'D4Packing.Capture.Files.SAHom.map_gIdg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_gIdg

/--
info:
'D4Packing.Capture.Files.SAHom.map_h3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_h3

/--
info:
'D4Packing.Capture.Files.SAHom.map_pW'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.SAHom.map_pW
