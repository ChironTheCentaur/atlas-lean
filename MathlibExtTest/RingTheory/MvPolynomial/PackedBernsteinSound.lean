/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.MvPolynomial.PackedBernsteinSound

/-!
# Axiom pins for the soundness of the packed Bernstein engine
-/

/--
info: 'PackedBernstein.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PackedBernstein.check_sound
