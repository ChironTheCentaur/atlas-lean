/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r18Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.017-0.04.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r18offS_eq : r18offS = KPack.offs 92 367 := by decide +kernel

theorem r18cv_eq : r18cv = FastEng.cvTab 92 := by decide +kernel

theorem r18tile0 :
    FastEng.tileOK 92 r18offS 0 3 r18cv r18PZ r18SC r18E r18Ml = true := by
  decide +kernel

theorem r18tile1 :
    FastEng.tileOK 92 r18offS 3 6 r18cv r18PZ r18SC r18E r18Ml = true := by
  decide +kernel

theorem r18tile2 :
    FastEng.tileOK 92 r18offS 6 9 r18cv r18PZ r18SC r18E r18Ml = true := by
  decide +kernel

theorem r18tile3 :
    FastEng.tileOK 92 r18offS 9 12 r18cv r18PZ r18SC r18E r18Ml = true := by
  decide +kernel

theorem r18tile4 :
    FastEng.tileOK 92 r18offS 12 16 r18cv r18PZ r18SC r18E r18Ml = true := by
  decide +kernel

theorem r18tile5 :
    FastEng.tileOK 92 r18offS 16 24 r18cv r18PZ r18SC r18E r18Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
