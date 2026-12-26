/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m7_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m7_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c02_2 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-617796841888), 382203158112, 0, 1⟩) = true := by decide +kernel
theorem c02_3 : chk2 1 true (row.cornerPoly 0 row.H2 ⟨(-235593683776), 382203158112, 0, 1⟩) = true := by decide +kernel
theorem c02_4 : chk2 0 true (row.cornerPoly 0 row.H2 ⟨146609474336, 382203158112, 0, 0⟩) = true := by decide +kernel
theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 191101579056, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-808898420944), 191101579056, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-617796841888), 382203158112, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-235593683776), 382203158112, 0, 1⟩) = true := by decide +kernel
theorem c10_4 : chk2 0 true (row.cornerPoly row.H1 0 ⟨146609474336, 382203158112, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m7_p00
