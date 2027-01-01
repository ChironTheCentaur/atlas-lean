/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r17Mat

/-! Class A row `low_t-0.4096-0.4356_a-0.075-0.08.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r17offS_eq : r17offS = KPack.offs 92 367 := by decide +kernel

theorem r17cv_eq : r17cv = FastEng.cvTab 92 := by decide +kernel

theorem r17tile0 :
    FastEng.tileOK 92 r17offS 0 3 r17cv r17PZ r17SC r17E r17Ml = true := by
  decide +kernel

theorem r17tile1 :
    FastEng.tileOK 92 r17offS 3 6 r17cv r17PZ r17SC r17E r17Ml = true := by
  decide +kernel

theorem r17tile2 :
    FastEng.tileOK 92 r17offS 6 9 r17cv r17PZ r17SC r17E r17Ml = true := by
  decide +kernel

theorem r17tile3 :
    FastEng.tileOK 92 r17offS 9 12 r17cv r17PZ r17SC r17E r17Ml = true := by
  decide +kernel

theorem r17tile4 :
    FastEng.tileOK 92 r17offS 12 16 r17cv r17PZ r17SC r17E r17Ml = true := by
  decide +kernel

theorem r17tile5 :
    FastEng.tileOK 92 r17offS 16 24 r17cv r17PZ r17SC r17E r17Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
