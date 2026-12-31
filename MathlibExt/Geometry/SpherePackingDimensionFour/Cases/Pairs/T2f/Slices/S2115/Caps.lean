/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2f.Slices.S2115.Tab

/-!
# Slice S2115: the rational caps of `Tab` are the caps of `Data`

`Tab.bQ`, `Tab.wQ` (the constants the charts are stated with) cast to `B`, `W` of the slice's system.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2f.S2115.Tab

theorem bQ_cast (i j : Fin 2) : (bQ i j : ℝ) = D4Packing.CasePairs.T2f.S2115.B i j := by
  fin_cases i <;> fin_cases j <;> norm_num [bQ, D4Packing.CasePairs.T2f.S2115.B]

theorem wQ_cast (i j : Fin 2) : (wQ i j : ℝ) = D4Packing.CasePairs.T2f.S2115.W i j := by
  fin_cases i <;> fin_cases j <;> norm_num [wQ, D4Packing.CasePairs.T2f.S2115.W]

end D4Packing.CasePairs.T2f.S2115.Tab
