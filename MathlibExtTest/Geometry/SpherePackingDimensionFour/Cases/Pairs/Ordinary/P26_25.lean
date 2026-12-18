/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.Pairs.P26_25

/-!
# Tests for the pair rows of the deposit file `pairs/26-25`

The pair types of the file are `(0, 0)` and `(0, 1)`, and both chart theorems use only the
standard axioms.
-/

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary.P26_25.Test

open D4Packing.CasePairs.Ordinary.F26_25

example : tab.ps = [((0 : Fin 2), (0 : Fin 2)), (0, 1)] := by decide

example : tab.n = [25, 1] := by decide

/-- info: 'D4Packing.CasePairs.Ordinary.P26_25.pair_0_0' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_0_0

/-- info: 'D4Packing.CasePairs.Ordinary.P26_25.pair_0_1' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pair_0_1

/-- info: 'D4Packing.CasePairs.Ordinary.FileTab.pairCharts' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FileTab.pairCharts

/-- info: 'D4Packing.CasePairs.Ordinary.FileTab.spec' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FileTab.spec

end D4Packing.CasePairs.Ordinary.P26_25.Test
