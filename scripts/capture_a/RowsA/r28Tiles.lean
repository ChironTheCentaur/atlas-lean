/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r28Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.2-0.3.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r28offS_eq : r28offS = KPack.offs 90 367 := by decide +kernel

theorem r28cv_eq : r28cv = FastEng.cvTab 90 := by decide +kernel

theorem r28tile0 :
    FastEng.tileOK 90 r28offS 0 3 r28cv r28PZ r28SC r28E r28Ml = true := by
  decide +kernel

theorem r28tile1 :
    FastEng.tileOK 90 r28offS 3 6 r28cv r28PZ r28SC r28E r28Ml = true := by
  decide +kernel

theorem r28tile2 :
    FastEng.tileOK 90 r28offS 6 9 r28cv r28PZ r28SC r28E r28Ml = true := by
  decide +kernel

theorem r28tile3 :
    FastEng.tileOK 90 r28offS 9 12 r28cv r28PZ r28SC r28E r28Ml = true := by
  decide +kernel

theorem r28tile4 :
    FastEng.tileOK 90 r28offS 12 16 r28cv r28PZ r28SC r28E r28Ml = true := by
  decide +kernel

theorem r28tile5 :
    FastEng.tileOK 90 r28offS 16 24 r28cv r28PZ r28SC r28E r28Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
