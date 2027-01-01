/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r20Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.06-0.065.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r20offS_eq : r20offS = KPack.offs 95 367 := by decide +kernel

theorem r20cv_eq : r20cv = FastEng.cvTab 95 := by decide +kernel

theorem r20tile0 :
    FastEng.tileOK 95 r20offS 0 3 r20cv r20PZ r20SC r20E r20Ml = true := by
  decide +kernel

theorem r20tile1 :
    FastEng.tileOK 95 r20offS 3 6 r20cv r20PZ r20SC r20E r20Ml = true := by
  decide +kernel

theorem r20tile2 :
    FastEng.tileOK 95 r20offS 6 9 r20cv r20PZ r20SC r20E r20Ml = true := by
  decide +kernel

theorem r20tile3 :
    FastEng.tileOK 95 r20offS 9 12 r20cv r20PZ r20SC r20E r20Ml = true := by
  decide +kernel

theorem r20tile4 :
    FastEng.tileOK 95 r20offS 12 16 r20cv r20PZ r20SC r20E r20Ml = true := by
  decide +kernel

theorem r20tile5 :
    FastEng.tileOK 95 r20offS 16 24 r20cv r20PZ r20SC r20E r20Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
