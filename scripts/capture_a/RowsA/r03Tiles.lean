/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r03Mat

/-! Class A row `low_t-0.36-0.4096_a-0.04-0.05.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r03offS_eq : r03offS = KPack.offs 93 367 := by decide +kernel

theorem r03cv_eq : r03cv = FastEng.cvTab 93 := by decide +kernel

theorem r03tile0 :
    FastEng.tileOK 93 r03offS 0 3 r03cv r03PZ r03SC r03E r03Ml = true := by
  decide +kernel

theorem r03tile1 :
    FastEng.tileOK 93 r03offS 3 6 r03cv r03PZ r03SC r03E r03Ml = true := by
  decide +kernel

theorem r03tile2 :
    FastEng.tileOK 93 r03offS 6 9 r03cv r03PZ r03SC r03E r03Ml = true := by
  decide +kernel

theorem r03tile3 :
    FastEng.tileOK 93 r03offS 9 12 r03cv r03PZ r03SC r03E r03Ml = true := by
  decide +kernel

theorem r03tile4 :
    FastEng.tileOK 93 r03offS 12 16 r03cv r03PZ r03SC r03E r03Ml = true := by
  decide +kernel

theorem r03tile5 :
    FastEng.tileOK 93 r03offS 16 24 r03cv r03PZ r03SC r03E r03Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
