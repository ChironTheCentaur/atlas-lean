/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-223499654288), 194125086428, 0, 0⟩) = true := by decide +kernel
theorem c10_6 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-29374567860), 97062543214, 0, 1⟩) = true := by decide +kernel
theorem c10_7 : chk2 0 true (row.cornerPoly row.H1 0 ⟨67687975354, 97062543214, 0, 0⟩) = true := by decide +kernel
theorem c10_8 : chk2 0 true (row.cornerPoly row.H1 0 ⟨164750518568, 388250172856, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 410861250000, 0, 1⟩) = true := by decide +kernel
theorem c12_1 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-589138750000), 410861250000, 0, 0⟩) = true := by decide +kernel
theorem c12_2 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-178277500000), 410861250000, 0, 1⟩) = true := by decide +kernel
theorem c12_3 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨232583750000, 205430625000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p01
