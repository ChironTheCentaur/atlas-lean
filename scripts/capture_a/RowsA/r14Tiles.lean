/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r14Mat

/-! Class A row `low_t-0.36-0.4096_a-0.3-0.4096.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r14offS_eq : r14offS = KPack.offs 88 367 := by decide +kernel

theorem r14cv_eq : r14cv = FastEng.cvTab 88 := by decide +kernel

theorem r14tile0 :
    FastEng.tileOK 88 r14offS 0 3 r14cv r14PZ r14SC r14E r14Ml = true := by
  decide +kernel

theorem r14tile1 :
    FastEng.tileOK 88 r14offS 3 6 r14cv r14PZ r14SC r14E r14Ml = true := by
  decide +kernel

theorem r14tile2 :
    FastEng.tileOK 88 r14offS 6 9 r14cv r14PZ r14SC r14E r14Ml = true := by
  decide +kernel

theorem r14tile3 :
    FastEng.tileOK 88 r14offS 9 12 r14cv r14PZ r14SC r14E r14Ml = true := by
  decide +kernel

theorem r14tile4 :
    FastEng.tileOK 88 r14offS 12 16 r14cv r14PZ r14SC r14E r14Ml = true := by
  decide +kernel

theorem r14tile5 :
    FastEng.tileOK 88 r14offS 16 24 r14cv r14PZ r14SC r14E r14Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
