/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r25Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.1-0.12.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r25offS_eq : r25offS = KPack.offs 93 367 := by decide +kernel

theorem r25cv_eq : r25cv = FastEng.cvTab 93 := by decide +kernel

theorem r25tile0 :
    FastEng.tileOK 93 r25offS 0 3 r25cv r25PZ r25SC r25E r25Ml = true := by
  decide +kernel

theorem r25tile1 :
    FastEng.tileOK 93 r25offS 3 6 r25cv r25PZ r25SC r25E r25Ml = true := by
  decide +kernel

theorem r25tile2 :
    FastEng.tileOK 93 r25offS 6 9 r25cv r25PZ r25SC r25E r25Ml = true := by
  decide +kernel

theorem r25tile3 :
    FastEng.tileOK 93 r25offS 9 12 r25cv r25PZ r25SC r25E r25Ml = true := by
  decide +kernel

theorem r25tile4 :
    FastEng.tileOK 93 r25offS 12 16 r25cv r25PZ r25SC r25E r25Ml = true := by
  decide +kernel

theorem r25tile5 :
    FastEng.tileOK 93 r25offS 16 24 r25cv r25PZ r25SC r25E r25Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
