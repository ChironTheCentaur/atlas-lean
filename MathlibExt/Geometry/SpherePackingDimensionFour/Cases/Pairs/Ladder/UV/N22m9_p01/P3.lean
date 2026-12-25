/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m9_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m9_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c12_4 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨438014375000, 102715312500, 0, 0⟩) = true := by decide +kernel
theorem c12_5 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨540729687500, 25678828125, 0, 0⟩) = true := by decide +kernel
theorem c12_6 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨566408515625, 25678828125, 0, 1⟩) = true := by decide +kernel
theorem c12_7 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨592087343750, 51357656250, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m9_p01
