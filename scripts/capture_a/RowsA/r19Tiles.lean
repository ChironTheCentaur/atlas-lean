/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r19Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.04-0.05.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r19offS_eq : r19offS = KPack.offs 93 367 := by decide +kernel

theorem r19cv_eq : r19cv = FastEng.cvTab 93 := by decide +kernel

theorem r19tile0 :
    FastEng.tileOK 93 r19offS 0 3 r19cv r19PZ r19SC r19E r19Ml = true := by
  decide +kernel

theorem r19tile1 :
    FastEng.tileOK 93 r19offS 3 6 r19cv r19PZ r19SC r19E r19Ml = true := by
  decide +kernel

theorem r19tile2 :
    FastEng.tileOK 93 r19offS 6 9 r19cv r19PZ r19SC r19E r19Ml = true := by
  decide +kernel

theorem r19tile3 :
    FastEng.tileOK 93 r19offS 9 12 r19cv r19PZ r19SC r19E r19Ml = true := by
  decide +kernel

theorem r19tile4 :
    FastEng.tileOK 93 r19offS 12 16 r19cv r19PZ r19SC r19E r19Ml = true := by
  decide +kernel

theorem r19tile5 :
    FastEng.tileOK 93 r19offS 16 24 r19cv r19PZ r19SC r19E r19Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
