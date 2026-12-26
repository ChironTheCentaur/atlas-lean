/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r02Mat

/-! Class A row `low_t-0.36-0.4096_a-0.015-0.04.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r02offS_eq : r02offS = KPack.offs 92 367 := by decide +kernel

theorem r02cv_eq : r02cv = FastEng.cvTab 92 := by decide +kernel

theorem r02tile0 :
    FastEng.tileOK 92 r02offS 0 3 r02cv r02PZ r02SC r02E r02Ml = true := by
  decide +kernel

theorem r02tile1 :
    FastEng.tileOK 92 r02offS 3 6 r02cv r02PZ r02SC r02E r02Ml = true := by
  decide +kernel

theorem r02tile2 :
    FastEng.tileOK 92 r02offS 6 9 r02cv r02PZ r02SC r02E r02Ml = true := by
  decide +kernel

theorem r02tile3 :
    FastEng.tileOK 92 r02offS 9 12 r02cv r02PZ r02SC r02E r02Ml = true := by
  decide +kernel

theorem r02tile4 :
    FastEng.tileOK 92 r02offS 12 16 r02cv r02PZ r02SC r02E r02Ml = true := by
  decide +kernel

theorem r02tile5 :
    FastEng.tileOK 92 r02offS 16 24 r02cv r02PZ r02SC r02E r02Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
