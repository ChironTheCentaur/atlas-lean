/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r08Mat

/-! Class A row `low_t-0.36-0.4096_a-0.08-0.09.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r08offS_eq : r08offS = KPack.offs 92 367 := by decide +kernel

theorem r08cv_eq : r08cv = FastEng.cvTab 92 := by decide +kernel

theorem r08tile0 :
    FastEng.tileOK 92 r08offS 0 3 r08cv r08PZ r08SC r08E r08Ml = true := by
  decide +kernel

theorem r08tile1 :
    FastEng.tileOK 92 r08offS 3 6 r08cv r08PZ r08SC r08E r08Ml = true := by
  decide +kernel

theorem r08tile2 :
    FastEng.tileOK 92 r08offS 6 9 r08cv r08PZ r08SC r08E r08Ml = true := by
  decide +kernel

theorem r08tile3 :
    FastEng.tileOK 92 r08offS 9 12 r08cv r08PZ r08SC r08E r08Ml = true := by
  decide +kernel

theorem r08tile4 :
    FastEng.tileOK 92 r08offS 12 16 r08cv r08PZ r08SC r08E r08Ml = true := by
  decide +kernel

theorem r08tile5 :
    FastEng.tileOK 92 r08offS 16 24 r08cv r08PZ r08SC r08E r08Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
