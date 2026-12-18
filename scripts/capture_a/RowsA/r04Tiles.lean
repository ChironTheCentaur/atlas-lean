/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r04Mat

/-! Class A row `low_t-0.36-0.4096_a-0.05-0.06.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r04offS_eq : r04offS = KPack.offs 95 367 := by decide +kernel

theorem r04cv_eq : r04cv = FastEng.cvTab 95 := by decide +kernel

theorem r04tile0 :
    FastEng.tileOK 95 r04offS 0 3 r04cv r04PZ r04SC r04E r04Ml = true := by
  decide +kernel

theorem r04tile1 :
    FastEng.tileOK 95 r04offS 3 6 r04cv r04PZ r04SC r04E r04Ml = true := by
  decide +kernel

theorem r04tile2 :
    FastEng.tileOK 95 r04offS 6 9 r04cv r04PZ r04SC r04E r04Ml = true := by
  decide +kernel

theorem r04tile3 :
    FastEng.tileOK 95 r04offS 9 12 r04cv r04PZ r04SC r04E r04Ml = true := by
  decide +kernel

theorem r04tile4 :
    FastEng.tileOK 95 r04offS 12 16 r04cv r04PZ r04SC r04E r04Ml = true := by
  decide +kernel

theorem r04tile5 :
    FastEng.tileOK 95 r04offS 16 24 r04cv r04PZ r04SC r04E r04Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
