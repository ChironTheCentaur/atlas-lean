/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r44Mat

/-! Class A row `low_t-0.4624-0.49_a-0.1-0.12.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r44offS_eq : r44offS = KPack.offs 92 367 := by decide +kernel

theorem r44cv_eq : r44cv = FastEng.cvTab 92 := by decide +kernel

theorem r44tile0 :
    FastEng.tileOK 92 r44offS 0 3 r44cv r44PZ r44SC r44E r44Ml = true := by
  decide +kernel

theorem r44tile1 :
    FastEng.tileOK 92 r44offS 3 6 r44cv r44PZ r44SC r44E r44Ml = true := by
  decide +kernel

theorem r44tile2 :
    FastEng.tileOK 92 r44offS 6 9 r44cv r44PZ r44SC r44E r44Ml = true := by
  decide +kernel

theorem r44tile3 :
    FastEng.tileOK 92 r44offS 9 12 r44cv r44PZ r44SC r44E r44Ml = true := by
  decide +kernel

theorem r44tile4 :
    FastEng.tileOK 92 r44offS 12 16 r44cv r44PZ r44SC r44E r44Ml = true := by
  decide +kernel

theorem r44tile5 :
    FastEng.tileOK 92 r44offS 16 24 r44cv r44PZ r44SC r44E r44Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
