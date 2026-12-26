/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r29Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.3-0.4624.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r29offS_eq : r29offS = KPack.offs 88 367 := by decide +kernel

theorem r29cv_eq : r29cv = FastEng.cvTab 88 := by decide +kernel

theorem r29tile0 :
    FastEng.tileOK 88 r29offS 0 3 r29cv r29PZ r29SC r29E r29Ml = true := by
  decide +kernel

theorem r29tile1 :
    FastEng.tileOK 88 r29offS 3 6 r29cv r29PZ r29SC r29E r29Ml = true := by
  decide +kernel

theorem r29tile2 :
    FastEng.tileOK 88 r29offS 6 9 r29cv r29PZ r29SC r29E r29Ml = true := by
  decide +kernel

theorem r29tile3 :
    FastEng.tileOK 88 r29offS 9 12 r29cv r29PZ r29SC r29E r29Ml = true := by
  decide +kernel

theorem r29tile4 :
    FastEng.tileOK 88 r29offS 12 16 r29cv r29PZ r29SC r29E r29Ml = true := by
  decide +kernel

theorem r29tile5 :
    FastEng.tileOK 88 r29offS 16 24 r29cv r29PZ r29SC r29E r29Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
