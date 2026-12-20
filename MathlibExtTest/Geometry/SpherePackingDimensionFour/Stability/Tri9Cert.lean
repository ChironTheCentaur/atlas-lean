/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Tri9Cert

/-!
# `Tri9Cert`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.Tri9Cert.evalA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.evalA

/--
info: 'D4Packing.Bridge.Tri9Cert.chebA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.chebA

/--
info: 'D4Packing.Bridge.Tri9Cert.cellValA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.cellValA

/--
info: 'D4Packing.Bridge.Tri9Cert.evalC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.evalC

/--
info: 'D4Packing.Bridge.Tri9Cert.chebC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.chebC

/--
info: 'D4Packing.Bridge.Tri9Cert.cellValC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.cellValC

/--
info: 'D4Packing.Bridge.Tri9Cert.evalD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.evalD

/--
info: 'D4Packing.Bridge.Tri9Cert.chebD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.chebD

/--
info: 'D4Packing.Bridge.Tri9Cert.cellValD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.cellValD

/--
info: 'D4Packing.Bridge.Tri9Cert.trD_val' does not depend on any axioms
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.trD_val

/--
info: 'D4Packing.Bridge.Tri9Cert.check_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.check_ok

/--
info: 'D4Packing.Bridge.Tri9Cert.triM9Check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri9Cert.triM9Check
