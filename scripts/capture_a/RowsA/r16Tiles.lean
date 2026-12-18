/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r16Mat

/-! Class A row `low_t-0.4096-0.4356_a-0.05-0.06.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r16offS_eq : r16offS = KPack.offs 94 367 := by decide +kernel

theorem r16cv_eq : r16cv = FastEng.cvTab 94 := by decide +kernel

theorem r16tile0 :
    FastEng.tileOK 94 r16offS 0 3 r16cv r16PZ r16SC r16E r16Ml = true := by
  decide +kernel

theorem r16tile1 :
    FastEng.tileOK 94 r16offS 3 6 r16cv r16PZ r16SC r16E r16Ml = true := by
  decide +kernel

theorem r16tile2 :
    FastEng.tileOK 94 r16offS 6 9 r16cv r16PZ r16SC r16E r16Ml = true := by
  decide +kernel

theorem r16tile3 :
    FastEng.tileOK 94 r16offS 9 12 r16cv r16PZ r16SC r16E r16Ml = true := by
  decide +kernel

theorem r16tile4 :
    FastEng.tileOK 94 r16offS 12 16 r16cv r16PZ r16SC r16E r16Ml = true := by
  decide +kernel

theorem r16tile5 :
    FastEng.tileOK 94 r16offS 16 24 r16cv r16PZ r16SC r16E r16Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
