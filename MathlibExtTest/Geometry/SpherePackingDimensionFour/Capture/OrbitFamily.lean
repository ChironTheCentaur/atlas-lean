/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitFamily

@[expose] public section

/-!
# Tests for `Capture.OrbitFamily`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitFamily`: each proved
declaration uses only `propext`, `Classical.choice` and `Quot.sound`.
-/

/--
info:
'D4Packing.Capture.Files.famPerm_gsig'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.famPerm_gsig

/--
info:
'D4Packing.Capture.Files.famPerm_famS'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.famPerm_famS

/--
info:
'D4Packing.Capture.Files.famPerm_famW'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.famPerm_famW
