/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.WeightedStrip
public import Mathlib

/-!
# Tests for `Scaling.WeightedStrip`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WeightedStrip

open StatMech.Ising.Scaling.WeightedStrip

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.cutDecay_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutDecay_add

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.cutDecay_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms cutDecay_smul

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.WStripVector.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WStripVector.sum

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.WStripVector.cos_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WStripVector.cos_smul

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.WStripVector.sin_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WStripVector.sin_smul

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.not_stripVector_cos_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms not_stripVector_cos_smul

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.norm_moveData_le_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_moveData_le_weighted

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.pow_mul_norm_invSemi_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pow_mul_norm_invSemi_le

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.offsetFourierDecay_moveR_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_moveR_of_weighted

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.offsetFourierDecay_moveL_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetFourierDecay_moveL_of_weighted

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.step_mul_exp_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms step_mul_exp_le_one

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.isClosed_derivGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isClosed_derivGraph

/--
info: 'StatMech.Ising.Scaling.WeightedStrip.derivPair_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms derivPair_of_real

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.WeightedStrip
