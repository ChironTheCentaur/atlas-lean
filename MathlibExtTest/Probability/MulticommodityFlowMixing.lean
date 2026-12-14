/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MulticommodityFlowMixing

/-!
# Sinclair's Theorem 8: API and Soundness Checks

Verifies `MathlibExt.Probability.Flows.exists_multicommodityFlow_load_le_sixteen_mul` and its
loop-erasure lemmas depend only on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.MulticommodityFlowMixing

open MathlibExt.Probability.Flows

/--
info: 'MathlibExt.Probability.Flows.pathEdges_loopErase_sublist' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms pathEdges_loopErase_sublist

/--
info: 'MathlibExt.Probability.Flows.exists_multicommodityFlow_load_le_sixteen_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_multicommodityFlow_load_le_sixteen_mul

end MathlibExtTest.Probability.MulticommodityFlowMixing
