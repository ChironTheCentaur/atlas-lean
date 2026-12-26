/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r11Mat

/-! Class A row `low_t-0.36-0.4096_a-0.12-0.16.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r11offS_eq : r11offS = KPack.offs 91 367 := by decide +kernel

theorem r11cv_eq : r11cv = FastEng.cvTab 91 := by decide +kernel

theorem r11tile0 :
    FastEng.tileOK 91 r11offS 0 3 r11cv r11PZ r11SC r11E r11Ml = true := by
  decide +kernel

theorem r11tile1 :
    FastEng.tileOK 91 r11offS 3 6 r11cv r11PZ r11SC r11E r11Ml = true := by
  decide +kernel

theorem r11tile2 :
    FastEng.tileOK 91 r11offS 6 9 r11cv r11PZ r11SC r11E r11Ml = true := by
  decide +kernel

theorem r11tile3 :
    FastEng.tileOK 91 r11offS 9 12 r11cv r11PZ r11SC r11E r11Ml = true := by
  decide +kernel

theorem r11tile4 :
    FastEng.tileOK 91 r11offS 12 16 r11cv r11PZ r11SC r11E r11Ml = true := by
  decide +kernel

theorem r11tile5 :
    FastEng.tileOK 91 r11offS 16 24 r11cv r11PZ r11SC r11E r11Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
