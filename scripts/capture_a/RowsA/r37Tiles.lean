/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r37Mat

/-! Class A row `low_t-0.4624-0.49_a-0.06-0.065.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r37offS_eq : r37offS = KPack.offs 93 367 := by decide +kernel

theorem r37cv_eq : r37cv = FastEng.cvTab 93 := by decide +kernel

theorem r37tile0 :
    FastEng.tileOK 93 r37offS 0 3 r37cv r37PZ r37SC r37E r37Ml = true := by
  decide +kernel

theorem r37tile1 :
    FastEng.tileOK 93 r37offS 3 6 r37cv r37PZ r37SC r37E r37Ml = true := by
  decide +kernel

theorem r37tile2 :
    FastEng.tileOK 93 r37offS 6 9 r37cv r37PZ r37SC r37E r37Ml = true := by
  decide +kernel

theorem r37tile3 :
    FastEng.tileOK 93 r37offS 9 12 r37cv r37PZ r37SC r37E r37Ml = true := by
  decide +kernel

theorem r37tile4 :
    FastEng.tileOK 93 r37offS 12 16 r37cv r37PZ r37SC r37E r37Ml = true := by
  decide +kernel

theorem r37tile5 :
    FastEng.tileOK 93 r37offS 16 24 r37cv r37PZ r37SC r37E r37Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
