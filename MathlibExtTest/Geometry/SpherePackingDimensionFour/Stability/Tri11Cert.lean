/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Tri11Cert

/-!
# `Tri11Cert`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.Tri11Cert.evalA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.evalA

/--
info: 'D4Packing.Bridge.Tri11Cert.chebA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.chebA

/--
info: 'D4Packing.Bridge.Tri11Cert.cellValA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.cellValA

/--
info: 'D4Packing.Bridge.Tri11Cert.evalC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.evalC

/--
info: 'D4Packing.Bridge.Tri11Cert.chebC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.chebC

/--
info: 'D4Packing.Bridge.Tri11Cert.cellValC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.cellValC

/--
info: 'D4Packing.Bridge.Tri11Cert.evalD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.evalD

/--
info: 'D4Packing.Bridge.Tri11Cert.chebD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.chebD

/--
info: 'D4Packing.Bridge.Tri11Cert.cellValD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.cellValD

/--
info: 'D4Packing.Bridge.Tri11Cert.trD_val' does not depend on any axioms
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.trD_val

/--
info: 'D4Packing.Bridge.Tri11Cert.check_ok' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.check_ok

/--
info: 'D4Packing.Bridge.Tri11Cert.triM11Check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.Tri11Cert.triM11Check
