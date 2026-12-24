/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m8_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m8_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_0 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-10000000000000000), 509140937855000, 0, 0⟩) = true := by decide +kernel
theorem c02_1 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-9490859062145000), 509140937855000, 0, 1⟩) = true := by decide +kernel
theorem c02_2 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-8981718124290000), 1018281875710000, 0, 0⟩) = true := by decide +kernel
theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-7963436248580000), 1018281875710000, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-6945154372870000), 1018281875710000, 0, 0⟩) = true := by decide +kernel
theorem c02_5 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-5926872497160000), 2036563751420000, 0, 1⟩) = true := by decide +kernel
theorem c02_6 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨(-3890308745740000), 2036563751420000, 0, 0⟩) = true := by decide +kernel
theorem c02_7 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-1853744994320000), 4073127502840000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m8_p01
