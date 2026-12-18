/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07Mat

/-! Class A row `low_t-0.36-0.4096_a-0.075-0.08.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r07offS_eq : r07offS = KPack.offs 95 367 := by decide +kernel

theorem r07cv_eq : r07cv = FastEng.cvTab 95 := by decide +kernel

theorem r07tile0 :
    FastEng.tileOK 95 r07offS 0 3 r07cv r07PZ r07SC r07E r07Ml = true := by
  decide +kernel

theorem r07tile1 :
    FastEng.tileOK 95 r07offS 3 6 r07cv r07PZ r07SC r07E r07Ml = true := by
  decide +kernel

theorem r07tile2 :
    FastEng.tileOK 95 r07offS 6 9 r07cv r07PZ r07SC r07E r07Ml = true := by
  decide +kernel

theorem r07tile3 :
    FastEng.tileOK 95 r07offS 9 12 r07cv r07PZ r07SC r07E r07Ml = true := by
  decide +kernel

theorem r07tile4 :
    FastEng.tileOK 95 r07offS 12 16 r07cv r07PZ r07SC r07E r07Ml = true := by
  decide +kernel

theorem r07tile5 :
    FastEng.tileOK 95 r07offS 16 24 r07cv r07PZ r07SC r07E r07Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
