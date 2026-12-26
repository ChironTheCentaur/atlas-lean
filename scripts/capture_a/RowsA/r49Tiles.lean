/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r49Mat

/-! Class A row `low_ladder_rho-0.6.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r49offS_eq : r49offS = KPack.offs 84 367 := by decide +kernel

theorem r49cv_eq : r49cv = FastEng.cvTab 84 := by decide +kernel

theorem r49tile0 :
    FastEng.tileOK 84 r49offS 0 3 r49cv r49PZ r49SC r49E r49Ml = true := by
  decide +kernel

theorem r49tile1 :
    FastEng.tileOK 84 r49offS 3 6 r49cv r49PZ r49SC r49E r49Ml = true := by
  decide +kernel

theorem r49tile2 :
    FastEng.tileOK 84 r49offS 6 9 r49cv r49PZ r49SC r49E r49Ml = true := by
  decide +kernel

theorem r49tile3 :
    FastEng.tileOK 84 r49offS 9 12 r49cv r49PZ r49SC r49E r49Ml = true := by
  decide +kernel

theorem r49tile4 :
    FastEng.tileOK 84 r49offS 12 16 r49cv r49PZ r49SC r49E r49Ml = true := by
  decide +kernel

theorem r49tile5 :
    FastEng.tileOK 84 r49offS 16 24 r49cv r49PZ r49SC r49E r49Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
