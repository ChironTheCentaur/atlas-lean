/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Boxes.Box29x3

/-!
# `Box29x3`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.raw_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.raw_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.numA_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.numA_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.evalA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.evalA

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.chebA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.chebA

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.cellValA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.cellValA

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.numB1_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.numB1_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.evalB1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.evalB1

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.chebB1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.chebB1

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.cellValB1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.cellValB1

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.numB2_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.numB2_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.evalB2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.evalB2

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.chebB2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.chebB2

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.cellValB2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.cellValB2

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.numB3_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.numB3_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.evalB3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.evalB3

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.chebB3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.chebB3

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.cellValB3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.cellValB3

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.hon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.hon

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.blocks_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.blocks_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.recs_ok' does not depend on any axioms
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.recs_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.tabs_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.tabs_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.dp_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.dp_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.ranks_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.ranks_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.check_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.check_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x3.boxCheck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x3.boxCheck
