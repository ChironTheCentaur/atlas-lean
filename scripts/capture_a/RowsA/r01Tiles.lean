/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r01Mat

/-! Class A row `low_t-0.36-0.3844_a-0.07-0.075.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r01offS_eq : r01offS = KPack.offs 91 367 := by decide +kernel

theorem r01cv_eq : r01cv = FastEng.cvTab 91 := by decide +kernel

theorem r01tile0 :
    FastEng.tileOK 91 r01offS 0 3 r01cv r01PZ r01SC r01E r01Ml = true := by
  decide +kernel

theorem r01tile1 :
    FastEng.tileOK 91 r01offS 3 6 r01cv r01PZ r01SC r01E r01Ml = true := by
  decide +kernel

theorem r01tile2 :
    FastEng.tileOK 91 r01offS 6 9 r01cv r01PZ r01SC r01E r01Ml = true := by
  decide +kernel

theorem r01tile3 :
    FastEng.tileOK 91 r01offS 9 12 r01cv r01PZ r01SC r01E r01Ml = true := by
  decide +kernel

theorem r01tile4 :
    FastEng.tileOK 91 r01offS 12 16 r01cv r01PZ r01SC r01E r01Ml = true := by
  decide +kernel

theorem r01tile5 :
    FastEng.tileOK 91 r01offS 16 24 r01cv r01PZ r01SC r01E r01Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
