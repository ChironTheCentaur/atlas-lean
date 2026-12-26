/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51Mat

/-! Class A row `low_ladder_rho-0.3.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r51offS_eq : r51offS = KPack.offs 83 367 := by decide +kernel

theorem r51cv_eq : r51cv = FastEng.cvTab 83 := by decide +kernel

theorem r51tile0 :
    FastEng.tileOK 83 r51offS 0 3 r51cv r51PZ r51SC r51E r51Ml = true := by
  decide +kernel

theorem r51tile1 :
    FastEng.tileOK 83 r51offS 3 6 r51cv r51PZ r51SC r51E r51Ml = true := by
  decide +kernel

theorem r51tile2 :
    FastEng.tileOK 83 r51offS 6 9 r51cv r51PZ r51SC r51E r51Ml = true := by
  decide +kernel

theorem r51tile3 :
    FastEng.tileOK 83 r51offS 9 12 r51cv r51PZ r51SC r51E r51Ml = true := by
  decide +kernel

theorem r51tile4 :
    FastEng.tileOK 83 r51offS 12 16 r51cv r51PZ r51SC r51E r51Ml = true := by
  decide +kernel

theorem r51tile5 :
    FastEng.tileOK 83 r51offS 16 24 r51cv r51PZ r51SC r51E r51Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
