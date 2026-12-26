/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m8_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m8_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨59419818594, 103139939532, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-250000000000), 13251953125, 0, 1⟩) = true := by decide +kernel
theorem c12_1 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-236748046875), 13251953125, 0, 0⟩) = true := by decide +kernel
theorem c12_2 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-223496093750), 26503906250, 0, 0⟩) = true := by decide +kernel
theorem c12_3 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-196992187500), 53007812500, 0, 0⟩) = true := by decide +kernel
theorem c12_4 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-143984375000), 53007812500, 0, 1⟩) = true := by decide +kernel
theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-90976562500), 53007812500, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-37968750000), 53007812500, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m8_p11
