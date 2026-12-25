/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_11 : chk2 1 true (row.cornerPoly row.H1 0 ⟨3283356143, 47775397912, 0, 1⟩) = true := by decide +kernel
theorem c10_12 : chk2 0 true (row.cornerPoly row.H1 0 ⟨51058754055, 95550795824, 0, 0⟩) = true := by decide +kernel
theorem c10_13 : chk2 0 true (row.cornerPoly row.H1 0 ⟨146609549879, 191101591646, 0, 0⟩) = true := by decide +kernel
theorem c10_14 : chk2 0 true (row.cornerPoly row.H1 0 ⟨337711141525, 23887698955, 0, 0⟩) = true := by decide +kernel
theorem c10_15 : chk2 0 true (row.cornerPoly row.H1 0 ⟨361598840480, 11943849478, 0, 0⟩) = true := by decide +kernel
theorem c10_16 : chk2 1 true (row.cornerPoly row.H1 0 ⟨373542689958, 5971924739, 0, 1⟩) = true := by decide +kernel
theorem c10_17 : chk2 0 true (row.cornerPoly row.H1 0 ⟨379514614697, 5971924739, 0, 0⟩) = true := by decide +kernel
theorem c10_18 : chk2 0 true (row.cornerPoly row.H1 0 ⟨385486539436, 47775397912, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
