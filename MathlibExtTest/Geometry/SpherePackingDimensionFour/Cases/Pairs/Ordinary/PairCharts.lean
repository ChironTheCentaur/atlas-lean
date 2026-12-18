/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.PairCharts

/-!
# Tests for the pair-chart engine glue

`coverOK` is live: `10x² − 10x + 3 > 0` on `[0, 1]` fails as one piece (a negative Bernstein
coefficient) and passes split in halves. A toy row `R(y, a, b) = y²` with bound `1` passes its
vertex chart on `[−1, 1]`, and the same row with bound `0` is rejected.
-/

set_option autoImplicit false

namespace D4Packing.CasePairs.Ordinary.Test

open PackedBernstein

example : coverOK [3, -10, 10] 1 2 0 [1] = false := by decide +kernel

example : coverOK [3, -10, 10] 2 2 0 [1, 1] = true := by decide +kernel

/-- The toy row `y²` with bound `1`. -/
def toy : PairRowZ := ⟨[0, 0, 1], [], [], 1, 1⟩

/-- The same row with bound `0` (false on `[−1, 1]`). -/
def toyBad : PairRowZ := ⟨[0, 0, 1], [], [], 1, 0⟩

theorem toy_ok : coverOK (chartQ toy [-1, 1 + 1] 1 2 1 [0] [0]) 1 2 0 [1] = true := by
  decide +kernel

example : coverOK (chartQ toyBad [-1, 1 + 1] 1 2 1 [0] [0]) 1 2 0 [1] = false := by
  decide +kernel

theorem toy_enc : RowEnc toy 2 (fun y => y ^ 2) (fun _ => 0) (fun _ => 0) 1 where
  hq := by decide
  hA y := by simp [toy, IPoly.ev_cons, IPoly.ev_nil]; ring
  hB1 y := by simp [toy, IPoly.ev_nil]
  hB2 y := by simp [toy, IPoly.ev_nil]
  hL := by simp [toy]
  lA := by decide
  lB1 := by decide
  lB2 := by decide

example (y : ℝ) (h0 : -1 ≤ y) (h1 : y ≤ 1) : y ^ 2 ≤ 1 := by
  have := vtx_le toy_enc (d := 1) (Cn := 1) (E := 1) (Ua := 0) (Ub := 0) one_pos (by decide)
    one_pos one_pos (ws := [1]) rfl toy_ok y h0 (by simpa using h1)
  simpa using this

/-- info: 'D4Packing.CasePairs.Ordinary.vtx_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms vtx_le

/-- info: 'D4Packing.CasePairs.Ordinary.edgeA_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms edgeA_le

/-- info: 'D4Packing.CasePairs.Ordinary.edgeB_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms edgeB_le

/-- info: 'D4Packing.CasePairs.Ordinary.pair_hV' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms pair_hV

/-- info: 'D4Packing.CasePairs.Ordinary.pair_hA' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms pair_hA

/-- info: 'D4Packing.CasePairs.Ordinary.pair_hB' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms pair_hB

/-- info: 'D4Packing.CasePairs.Ordinary.chart_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms chart_le

/-- info: 'D4Packing.CasePairs.Ordinary.nonneg01_of_cover' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nonneg01_of_cover

end D4Packing.CasePairs.Ordinary.Test
