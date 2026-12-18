/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r32Mat

/-! Class A row `low_t-0.4356-0.4624_a-0.05-0.06.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r32offS_eq : r32offS = KPack.offs 93 367 := by decide +kernel

theorem r32cv_eq : r32cv = FastEng.cvTab 93 := by decide +kernel

theorem r32tile0 :
    FastEng.tileOK 93 r32offS 0 3 r32cv r32PZ r32SC r32E r32Ml = true := by
  decide +kernel

theorem r32tile1 :
    FastEng.tileOK 93 r32offS 3 6 r32cv r32PZ r32SC r32E r32Ml = true := by
  decide +kernel

theorem r32tile2 :
    FastEng.tileOK 93 r32offS 6 9 r32cv r32PZ r32SC r32E r32Ml = true := by
  decide +kernel

theorem r32tile3 :
    FastEng.tileOK 93 r32offS 9 12 r32cv r32PZ r32SC r32E r32Ml = true := by
  decide +kernel

theorem r32tile4 :
    FastEng.tileOK 93 r32offS 12 16 r32cv r32PZ r32SC r32E r32Ml = true := by
  decide +kernel

theorem r32tile5 :
    FastEng.tileOK 93 r32offS 16 24 r32cv r32PZ r32SC r32E r32Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
