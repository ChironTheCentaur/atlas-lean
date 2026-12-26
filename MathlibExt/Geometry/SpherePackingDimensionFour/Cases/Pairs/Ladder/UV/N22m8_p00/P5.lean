/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N22m8_p00.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N22m8_p00

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem c10_7 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-856673812122), 47775395960, 0, 0⟩) = true := by decide +kernel
theorem c10_8 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-808898416162), 47775395959, 0, 1⟩) = true := by decide +kernel
theorem c10_9 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-761123020203), 47775395960, 0, 0⟩) = true := by decide +kernel
theorem c10_10 : chk2 0 true (row.cornerPoly row.H1 0 ⟨(-713347624243), 95550791920, 0, 0⟩) = true := by decide +kernel
theorem c10_11 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-617796832323), 382203167678, 0, 1⟩) = true := by decide +kernel
theorem c10_12 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-235593664645), 191101583839, 0, 1⟩) = true := by decide +kernel
theorem c10_13 : chk2 1 true (row.cornerPoly row.H1 0 ⟨(-44492080806), 191101583839, 0, 1⟩) = true := by decide +kernel
theorem c10_14 : chk2 0 true (row.cornerPoly row.H1 0 ⟨146609503033, 382203167678, 0, 0⟩) = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N22m8_p00
