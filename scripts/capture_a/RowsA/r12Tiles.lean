/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r12Mat

/-! Class A row `low_t-0.36-0.4096_a-0.16-0.2.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r12offS_eq : r12offS = KPack.offs 90 367 := by decide +kernel

theorem r12cv_eq : r12cv = FastEng.cvTab 90 := by decide +kernel

theorem r12tile0 :
    FastEng.tileOK 90 r12offS 0 3 r12cv r12PZ r12SC r12E r12Ml = true := by
  decide +kernel

theorem r12tile1 :
    FastEng.tileOK 90 r12offS 3 6 r12cv r12PZ r12SC r12E r12Ml = true := by
  decide +kernel

theorem r12tile2 :
    FastEng.tileOK 90 r12offS 6 9 r12cv r12PZ r12SC r12E r12Ml = true := by
  decide +kernel

theorem r12tile3 :
    FastEng.tileOK 90 r12offS 9 12 r12cv r12PZ r12SC r12E r12Ml = true := by
  decide +kernel

theorem r12tile4 :
    FastEng.tileOK 90 r12offS 12 16 r12cv r12PZ r12SC r12E r12Ml = true := by
  decide +kernel

theorem r12tile5 :
    FastEng.tileOK 90 r12offS 16 24 r12cv r12PZ r12SC r12E r12Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
