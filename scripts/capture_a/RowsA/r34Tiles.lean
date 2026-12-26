/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r34Mat

/-! Class A row `low_t-0.4624-0.49_a-0.019-0.04.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r34offS_eq : r34offS = KPack.offs 91 367 := by decide +kernel

theorem r34cv_eq : r34cv = FastEng.cvTab 91 := by decide +kernel

theorem r34tile0 :
    FastEng.tileOK 91 r34offS 0 3 r34cv r34PZ r34SC r34E r34Ml = true := by
  decide +kernel

theorem r34tile1 :
    FastEng.tileOK 91 r34offS 3 6 r34cv r34PZ r34SC r34E r34Ml = true := by
  decide +kernel

theorem r34tile2 :
    FastEng.tileOK 91 r34offS 6 9 r34cv r34PZ r34SC r34E r34Ml = true := by
  decide +kernel

theorem r34tile3 :
    FastEng.tileOK 91 r34offS 9 12 r34cv r34PZ r34SC r34E r34Ml = true := by
  decide +kernel

theorem r34tile4 :
    FastEng.tileOK 91 r34offS 12 16 r34cv r34PZ r34SC r34E r34Ml = true := by
  decide +kernel

theorem r34tile5 :
    FastEng.tileOK 91 r34offS 16 24 r34cv r34PZ r34SC r34E r34Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
