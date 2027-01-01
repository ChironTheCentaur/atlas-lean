/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r33Mat

/-! Class A row `low_t-0.4489-0.4624_a-0.075-0.08.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r33offS_eq : r33offS = KPack.offs 94 367 := by decide +kernel

theorem r33cv_eq : r33cv = FastEng.cvTab 94 := by decide +kernel

theorem r33tile0 :
    FastEng.tileOK 94 r33offS 0 3 r33cv r33PZ r33SC r33E r33Ml = true := by
  decide +kernel

theorem r33tile1 :
    FastEng.tileOK 94 r33offS 3 6 r33cv r33PZ r33SC r33E r33Ml = true := by
  decide +kernel

theorem r33tile2 :
    FastEng.tileOK 94 r33offS 6 9 r33cv r33PZ r33SC r33E r33Ml = true := by
  decide +kernel

theorem r33tile3 :
    FastEng.tileOK 94 r33offS 9 12 r33cv r33PZ r33SC r33E r33Ml = true := by
  decide +kernel

theorem r33tile4 :
    FastEng.tileOK 94 r33offS 12 16 r33cv r33PZ r33SC r33E r33Ml = true := by
  decide +kernel

theorem r33tile5 :
    FastEng.tileOK 94 r33offS 16 24 r33cv r33PZ r33SC r33E r33Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
