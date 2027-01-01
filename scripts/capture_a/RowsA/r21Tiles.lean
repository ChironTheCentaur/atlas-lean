/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r21Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.065-0.07.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r21offS_eq : r21offS = KPack.offs 95 367 := by decide +kernel

theorem r21cv_eq : r21cv = FastEng.cvTab 95 := by decide +kernel

theorem r21tile0 :
    FastEng.tileOK 95 r21offS 0 3 r21cv r21PZ r21SC r21E r21Ml = true := by
  decide +kernel

theorem r21tile1 :
    FastEng.tileOK 95 r21offS 3 6 r21cv r21PZ r21SC r21E r21Ml = true := by
  decide +kernel

theorem r21tile2 :
    FastEng.tileOK 95 r21offS 6 9 r21cv r21PZ r21SC r21E r21Ml = true := by
  decide +kernel

theorem r21tile3 :
    FastEng.tileOK 95 r21offS 9 12 r21cv r21PZ r21SC r21E r21Ml = true := by
  decide +kernel

theorem r21tile4 :
    FastEng.tileOK 95 r21offS 12 16 r21cv r21PZ r21SC r21E r21Ml = true := by
  decide +kernel

theorem r21tile5 :
    FastEng.tileOK 95 r21offS 16 24 r21cv r21PZ r21SC r21E r21Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
