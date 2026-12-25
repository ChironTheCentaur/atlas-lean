/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ladder.UV.N23m3_p01.Row

@[expose] public section

namespace D4Packing.CasePairs.Ladder.UV.N23m3_p01

open D4Packing.MarkedBridge D4Packing.MarkedBridge.UVK D4Packing.Scalar

theorem s_2 : row.stripOKS ⟨102524, 62585, 1, 0⟩ = true := by decide +kernel

end D4Packing.CasePairs.Ladder.UV.N23m3_p01
