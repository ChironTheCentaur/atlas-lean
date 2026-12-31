/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m5_p11.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m5_p11

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_0 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-1000000000000), 411408949738, 0, 1⟩) = true := by decide +kernel
theorem c10_1 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-588591050262), 411408949739, 0, 0⟩) = true := by decide +kernel
theorem c10_2 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-177182100523), 411408949739, 0, 1⟩) = true := by decide +kernel
theorem c10_3 : chk2 0 true (row.cornerPoly row.H1 0 ⟨234226849216, 411408949739, 0, 0⟩) = true := by decide +kernel
theorem c12_0 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-1000000000000), 211402125000, 0, 1⟩) = true := by decide +kernel
theorem c12_1 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-788597875000), 211402125000, 0, 0⟩) = true := by decide +kernel
theorem c12_2 : chk2 0 true (row.cornerPoly row.H1 row.H2 ⟨(-577195750000), 422804250000, 0, 0⟩) = true := by decide +kernel
theorem c12_3 : chk2 1 true (row.cornerPoly row.H1 row.H2 ⟨(-154391500000), 422804250000, 0, 1⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m5_p11
