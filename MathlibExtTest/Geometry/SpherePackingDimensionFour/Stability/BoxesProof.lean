/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.BoxesProof

/-!
# `BoxesProof`: axiom audit

Every theorem of the module, with its axioms pinned by `#guard_msgs`.
-/

/--
info: 'D4Packing.Bridge.boxesCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Bridge.boxesCheck
