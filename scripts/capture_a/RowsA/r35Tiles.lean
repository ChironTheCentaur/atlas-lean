/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35Mat

/-! Class A row `low_t-0.4624-0.49_a-0.04-0.05.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r35offS_eq : r35offS = KPack.offs 93 367 := by decide +kernel

theorem r35cv_eq : r35cv = FastEng.cvTab 93 := by decide +kernel

theorem r35tile0 :
    FastEng.tileOK 93 r35offS 0 3 r35cv r35PZ r35SC r35E r35Ml = true := by
  decide +kernel

theorem r35tile1 :
    FastEng.tileOK 93 r35offS 3 6 r35cv r35PZ r35SC r35E r35Ml = true := by
  decide +kernel

theorem r35tile2 :
    FastEng.tileOK 93 r35offS 6 9 r35cv r35PZ r35SC r35E r35Ml = true := by
  decide +kernel

theorem r35tile3 :
    FastEng.tileOK 93 r35offS 9 12 r35cv r35PZ r35SC r35E r35Ml = true := by
  decide +kernel

theorem r35tile4 :
    FastEng.tileOK 93 r35offS 12 16 r35cv r35PZ r35SC r35E r35Ml = true := by
  decide +kernel

theorem r35tile5 :
    FastEng.tileOK 93 r35offS 16 24 r35cv r35PZ r35SC r35E r35Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
