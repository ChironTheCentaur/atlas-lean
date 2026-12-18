/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41Mat

/-! Class A row `low_t-0.4624-0.49_a-0.08-0.085.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r41offS_eq : r41offS = KPack.offs 90 367 := by decide +kernel

theorem r41cv_eq : r41cv = FastEng.cvTab 90 := by decide +kernel

theorem r41tile0 :
    FastEng.tileOK 90 r41offS 0 3 r41cv r41PZ r41SC r41E r41Ml = true := by
  decide +kernel

theorem r41tile1 :
    FastEng.tileOK 90 r41offS 3 6 r41cv r41PZ r41SC r41E r41Ml = true := by
  decide +kernel

theorem r41tile2 :
    FastEng.tileOK 90 r41offS 6 9 r41cv r41PZ r41SC r41E r41Ml = true := by
  decide +kernel

theorem r41tile3 :
    FastEng.tileOK 90 r41offS 9 12 r41cv r41PZ r41SC r41E r41Ml = true := by
  decide +kernel

theorem r41tile4 :
    FastEng.tileOK 90 r41offS 12 16 r41cv r41PZ r41SC r41E r41Ml = true := by
  decide +kernel

theorem r41tile5 :
    FastEng.tileOK 90 r41offS 16 24 r41cv r41PZ r41SC r41E r41Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
