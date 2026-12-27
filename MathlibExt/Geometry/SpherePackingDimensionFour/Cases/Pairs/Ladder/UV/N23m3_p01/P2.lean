/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_1 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-225734362689), 6066409327, 0, 1⟩) = true := by decide +kernel
theorem c10_2 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-219667953362), 6066409328, 0, 0⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-213601544034), 12132818656, 0, 0⟩) = true := by decide +kernel
theorem c10_4 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-201468725378), 48531274623, 0, 1⟩) = true := by decide +kernel
theorem c10_5 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-152937450755), 48531274622, 0, 0⟩) = true := by decide +kernel
theorem c10_6 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-104406176133), 48531274623, 0, 1⟩) = true := by decide +kernel
theorem c10_7 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-55874901510), 97062549245, 0, 1⟩) = true := by decide +kernel
theorem c10_8 : chk2 1 true (row.cornerPoly row.H1 0 ⟨41187647735, 48531274622, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p01
