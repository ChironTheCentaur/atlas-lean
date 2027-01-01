/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40Mat

/-! Class A row `low_t-0.4624-0.49_a-0.075-0.08.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r40offS_eq : r40offS = KPack.offs 89 367 := by decide +kernel

theorem r40cv_eq : r40cv = FastEng.cvTab 89 := by decide +kernel

theorem r40tile0 :
    FastEng.tileOK 89 r40offS 0 3 r40cv r40PZ r40SC r40E r40Ml = true := by
  decide +kernel

theorem r40tile1 :
    FastEng.tileOK 89 r40offS 3 6 r40cv r40PZ r40SC r40E r40Ml = true := by
  decide +kernel

theorem r40tile2 :
    FastEng.tileOK 89 r40offS 6 9 r40cv r40PZ r40SC r40E r40Ml = true := by
  decide +kernel

theorem r40tile3 :
    FastEng.tileOK 89 r40offS 9 12 r40cv r40PZ r40SC r40E r40Ml = true := by
  decide +kernel

theorem r40tile4 :
    FastEng.tileOK 89 r40offS 12 16 r40cv r40PZ r40SC r40E r40Ml = true := by
  decide +kernel

theorem r40tile5 :
    FastEng.tileOK 89 r40offS 16 24 r40cv r40PZ r40SC r40E r40Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
