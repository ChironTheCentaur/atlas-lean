/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r26Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.12-0.16.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r26offS_eq : r26offS = KPack.offs 92 367 := by decide +kernel

theorem r26cv_eq : r26cv = FastEng.cvTab 92 := by decide +kernel

theorem r26tile0 :
    FastEng.tileOK 92 r26offS 0 3 r26cv r26PZ r26SC r26E r26Ml = true := by
  decide +kernel

theorem r26tile1 :
    FastEng.tileOK 92 r26offS 3 6 r26cv r26PZ r26SC r26E r26Ml = true := by
  decide +kernel

theorem r26tile2 :
    FastEng.tileOK 92 r26offS 6 9 r26cv r26PZ r26SC r26E r26Ml = true := by
  decide +kernel

theorem r26tile3 :
    FastEng.tileOK 92 r26offS 9 12 r26cv r26PZ r26SC r26E r26Ml = true := by
  decide +kernel

theorem r26tile4 :
    FastEng.tileOK 92 r26offS 12 16 r26cv r26PZ r26SC r26E r26Ml = true := by
  decide +kernel

theorem r26tile5 :
    FastEng.tileOK 92 r26offS 16 24 r26cv r26PZ r26SC r26E r26Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
