/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Tri10Cert

/-!
# `Tri10Cert`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.Tri10Cert.evalA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.evalA

/--
info: 'D4Packing.Bridge.Tri10Cert.chebA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.chebA

/--
info: 'D4Packing.Bridge.Tri10Cert.cellValA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.cellValA

/--
info: 'D4Packing.Bridge.Tri10Cert.evalC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.evalC

/--
info: 'D4Packing.Bridge.Tri10Cert.chebC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.chebC

/--
info: 'D4Packing.Bridge.Tri10Cert.cellValC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.cellValC

/--
info: 'D4Packing.Bridge.Tri10Cert.evalD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.evalD

/--
info: 'D4Packing.Bridge.Tri10Cert.chebD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.chebD

/--
info: 'D4Packing.Bridge.Tri10Cert.cellValD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.cellValD

/--
info: 'D4Packing.Bridge.Tri10Cert.trD_val' does not depend on any axioms
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.trD_val

/--
info: 'D4Packing.Bridge.Tri10Cert.check_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.check_ok

/--
info: 'D4Packing.Bridge.Tri10Cert.triM10Check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri10Cert.triM10Check
