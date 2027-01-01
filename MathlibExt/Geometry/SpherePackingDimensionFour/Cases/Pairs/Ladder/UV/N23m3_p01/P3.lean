/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_9 : chk2 0 true (row.cornerPoly row.H1 0 ⟨89718922357, 48531274623, 0, 0⟩) = true := by decide +kernel
theorem cE_0 : chk2 0 true (row.edgePoly ⟨(-250000000000), 25405875000, 0, 0⟩) = true := by decide +kernel
theorem cE_1 : chk2 3 true (row.edgePoly ⟨(-224594125000), 12702937500, 0, 3⟩) = true := by decide +kernel
theorem cE_2 : chk2 0 true (row.edgePoly ⟨(-211891187500), 12702937500, 0, 0⟩) = true := by decide +kernel
theorem cE_3 : chk2 0 true (row.edgePoly ⟨(-199188250000), 50811750000, 0, 0⟩) = true := by decide +kernel
theorem cE_4 : chk2 0 true (row.edgePoly ⟨(-148376500000), 101623500000, 0, 0⟩) = true := by decide +kernel
theorem cE_5 : chk2 0 true (row.edgePoly ⟨(-46753000000), 203247000000, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p01
