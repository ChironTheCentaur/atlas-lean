/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Boxes.Box29x2

/-!
# `Box29x2`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.raw_eq' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.raw_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.numA_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.numA_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.evalA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.evalA

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.chebA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.chebA

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.cellValA' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.cellValA

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.numB1_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.numB1_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.evalB1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.evalB1

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.chebB1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.chebB1

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.cellValB1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.cellValB1

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.numB2_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.numB2_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.evalB2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.evalB2

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.chebB2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.chebB2

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.cellValB2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.cellValB2

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.numB3_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.numB3_eq

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.evalB3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.evalB3

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.chebB3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.chebB3

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.cellValB3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.cellValB3

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.hon' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.hon

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.blocks_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.blocks_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.recs_ok' does not depend on any axioms
-/
#guard_msgs in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.recs_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.tabs_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.tabs_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.dp_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.dp_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.ranks_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.ranks_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.check_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.check_ok

/--
info: 'D4Packing.Bridge.BoxCert.Box29x2.boxCheck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.BoxCert.Box29x2.boxCheck
