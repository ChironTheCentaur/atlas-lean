/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r24Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.09-0.1.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r24offS_eq : r24offS = KPack.offs 94 367 := by decide +kernel

theorem r24cv_eq : r24cv = FastEng.cvTab 94 := by decide +kernel

theorem r24tile0 :
    FastEng.tileOK 94 r24offS 0 3 r24cv r24PZ r24SC r24E r24Ml = true := by
  decide +kernel

theorem r24tile1 :
    FastEng.tileOK 94 r24offS 3 6 r24cv r24PZ r24SC r24E r24Ml = true := by
  decide +kernel

theorem r24tile2 :
    FastEng.tileOK 94 r24offS 6 9 r24cv r24PZ r24SC r24E r24Ml = true := by
  decide +kernel

theorem r24tile3 :
    FastEng.tileOK 94 r24offS 9 12 r24cv r24PZ r24SC r24E r24Ml = true := by
  decide +kernel

theorem r24tile4 :
    FastEng.tileOK 94 r24offS 12 16 r24cv r24PZ r24SC r24E r24Ml = true := by
  decide +kernel

theorem r24tile5 :
    FastEng.tileOK 94 r24offS 16 24 r24cv r24PZ r24SC r24E r24Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
