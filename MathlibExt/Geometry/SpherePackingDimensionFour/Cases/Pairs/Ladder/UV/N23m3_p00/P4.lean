/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_15 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨361598840480, 11943849478, 0, 0⟩) = true := by decide +kernel
theorem c02_16 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨373542689958, 5971924739, 0, 1⟩) = true := by decide +kernel
theorem c02_17 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨379514614697, 5971924739, 0, 0⟩) = true := by decide +kernel
theorem c02_18 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨385486539436, 47775397912, 0, 0⟩) = true := by decide +kernel
theorem c02_19 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨433261937348, 95550795824, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 191101591646, 0, 0⟩) = true := by decide +kernel
theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-808898408354), 23887698955, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-785010709399), 23887698956, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p00
