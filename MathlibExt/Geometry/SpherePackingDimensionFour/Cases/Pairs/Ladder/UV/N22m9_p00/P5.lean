/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_5 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-293743750000000), 970625625000000, 0, 1⟩) = true := by decide +kernel
theorem c12_6 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨676881875000000, 970625625000000, 0, 0⟩) = true := by decide +kernel
theorem c12_7 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨1647507500000000, 1941251250000000, 0, 0⟩) = true := by decide +kernel
theorem c12_8 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨3588758750000000, 970625625000000, 0, 0⟩) = true := by decide +kernel
theorem c12_9 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨4559384375000000, 485312812500000, 0, 0⟩) = true := by decide +kernel
theorem c12_10 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨5044697187500000, 242656406250000, 0, 0⟩) = true := by decide +kernel
theorem c12_11 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨5287353593750000, 121328203125000, 0, 0⟩) = true := by decide +kernel
theorem c12_12 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨5408681796875000, 60664101562500, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p00
