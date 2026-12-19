/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Pairs.P31_25

/-!
# Tests for the pair rows of the deposit file `pairs/31-25`

The pair chart theorems use the standard axioms only.
-/

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary.P31_25.Test

/-- info: 'D4Packing.CasePairs.Ordinary.P31_25.pair_0_0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_0_0

/-- info: 'D4Packing.CasePairs.Ordinary.P31_25.pair_0_1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_0_1

/-- info: 'D4Packing.CasePairs.Ordinary.P31_25.pair_1_1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_1_1

end D4Packing.CasePairs.Ordinary.P31_25.Test
