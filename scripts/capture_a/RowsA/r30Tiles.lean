/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r30Mat

/-! Class A row `low_t-0.4356-0.4489_a-0.075-0.0775.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r30offS_eq : r30offS = KPack.offs 94 367 := by decide +kernel

theorem r30cv_eq : r30cv = FastEng.cvTab 94 := by decide +kernel

theorem r30tile0 :
    FastEng.tileOK 94 r30offS 0 3 r30cv r30PZ r30SC r30E r30Ml = true := by
  decide +kernel

theorem r30tile1 :
    FastEng.tileOK 94 r30offS 3 6 r30cv r30PZ r30SC r30E r30Ml = true := by
  decide +kernel

theorem r30tile2 :
    FastEng.tileOK 94 r30offS 6 9 r30cv r30PZ r30SC r30E r30Ml = true := by
  decide +kernel

theorem r30tile3 :
    FastEng.tileOK 94 r30offS 9 12 r30cv r30PZ r30SC r30E r30Ml = true := by
  decide +kernel

theorem r30tile4 :
    FastEng.tileOK 94 r30offS 12 16 r30cv r30PZ r30SC r30E r30Ml = true := by
  decide +kernel

theorem r30tile5 :
    FastEng.tileOK 94 r30offS 16 24 r30cv r30PZ r30SC r30E r30Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
