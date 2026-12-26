/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r15Mat

/-! Class A row `low_t-0.3844-0.4096_a-0.07-0.075.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r15offS_eq : r15offS = KPack.offs 92 367 := by decide +kernel

theorem r15cv_eq : r15cv = FastEng.cvTab 92 := by decide +kernel

theorem r15tile0 :
    FastEng.tileOK 92 r15offS 0 3 r15cv r15PZ r15SC r15E r15Ml = true := by
  decide +kernel

theorem r15tile1 :
    FastEng.tileOK 92 r15offS 3 6 r15cv r15PZ r15SC r15E r15Ml = true := by
  decide +kernel

theorem r15tile2 :
    FastEng.tileOK 92 r15offS 6 9 r15cv r15PZ r15SC r15E r15Ml = true := by
  decide +kernel

theorem r15tile3 :
    FastEng.tileOK 92 r15offS 9 12 r15cv r15PZ r15SC r15E r15Ml = true := by
  decide +kernel

theorem r15tile4 :
    FastEng.tileOK 92 r15offS 12 16 r15cv r15PZ r15SC r15E r15Ml = true := by
  decide +kernel

theorem r15tile5 :
    FastEng.tileOK 92 r15offS 16 24 r15cv r15PZ r15SC r15E r15Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
