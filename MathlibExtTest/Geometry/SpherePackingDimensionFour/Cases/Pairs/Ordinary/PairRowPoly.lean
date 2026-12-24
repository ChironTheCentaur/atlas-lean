/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairRowPoly

/-!
# Tests for the pair rows as coefficient lists

The lists are computable (`Z₂ = (4x² − 1)/3`, integer scaling), a non-integral scaling is
caught by `IsZ`, and the main theorems use the standard axioms only.
-/

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary.Test

example : zq 2 = [-1 / 3, 0, 4 / 3] := by decide +kernel

example : QPoly.toZ [-1 / 3, 0, 4 / 3] 3 = [-1, 0, 4] := by decide +kernel

example : QPoly.IsZ 3 [-1 / 3, 0, 4 / 3] := by decide +kernel

example : ¬ QPoly.IsZ 2 [-1 / 3, 0, 4 / 3] := by decide +kernel

/-- info: 'D4Packing.CasePairs.Ordinary.QPoly.ev_toZ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QPoly.ev_toZ

/-- info: 'D4Packing.CasePairs.Ordinary.ev_zq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ev_zq

/-- info: 'D4Packing.CasePairs.Ordinary.G2_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms G2_eq

/-- info: 'D4Packing.CasePairs.Ordinary.rowP_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rowP_eq

/-- info: 'D4Packing.CasePairs.Ordinary.rowEnc_of' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rowEnc_of

/-- info: 'D4Packing.CasePairs.Ordinary.pairCharts_of' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairCharts_of

/-- info: 'D4Packing.CasePairs.Ordinary.pairCharts_row' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pairCharts_row

end D4Packing.CasePairs.Ordinary.Test
