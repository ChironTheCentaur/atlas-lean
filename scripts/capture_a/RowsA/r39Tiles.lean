/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r39Mat

/-! Class A row `low_t-0.4624-0.49_a-0.07-0.075.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r39offS_eq : r39offS = KPack.offs 90 367 := by decide +kernel

theorem r39cv_eq : r39cv = FastEng.cvTab 90 := by decide +kernel

theorem r39tile0 :
    FastEng.tileOK 90 r39offS 0 3 r39cv r39PZ r39SC r39E r39Ml = true := by
  decide +kernel

theorem r39tile1 :
    FastEng.tileOK 90 r39offS 3 6 r39cv r39PZ r39SC r39E r39Ml = true := by
  decide +kernel

theorem r39tile2 :
    FastEng.tileOK 90 r39offS 6 9 r39cv r39PZ r39SC r39E r39Ml = true := by
  decide +kernel

theorem r39tile3 :
    FastEng.tileOK 90 r39offS 9 12 r39cv r39PZ r39SC r39E r39Ml = true := by
  decide +kernel

theorem r39tile4 :
    FastEng.tileOK 90 r39offS 12 16 r39cv r39PZ r39SC r39E r39Ml = true := by
  decide +kernel

theorem r39tile5 :
    FastEng.tileOK 90 r39offS 16 24 r39cv r39PZ r39SC r39E r39Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
