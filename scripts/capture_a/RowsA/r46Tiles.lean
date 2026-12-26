/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r46Mat

/-! Class A row `low_t-0.4624-0.49_a-0.16-0.2.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r46offS_eq : r46offS = KPack.offs 91 367 := by decide +kernel

theorem r46cv_eq : r46cv = FastEng.cvTab 91 := by decide +kernel

theorem r46tile0 :
    FastEng.tileOK 91 r46offS 0 3 r46cv r46PZ r46SC r46E r46Ml = true := by
  decide +kernel

theorem r46tile1 :
    FastEng.tileOK 91 r46offS 3 6 r46cv r46PZ r46SC r46E r46Ml = true := by
  decide +kernel

theorem r46tile2 :
    FastEng.tileOK 91 r46offS 6 9 r46cv r46PZ r46SC r46E r46Ml = true := by
  decide +kernel

theorem r46tile3 :
    FastEng.tileOK 91 r46offS 9 12 r46cv r46PZ r46SC r46E r46Ml = true := by
  decide +kernel

theorem r46tile4 :
    FastEng.tileOK 91 r46offS 12 16 r46cv r46PZ r46SC r46E r46Ml = true := by
  decide +kernel

theorem r46tile5 :
    FastEng.tileOK 91 r46offS 16 24 r46cv r46PZ r46SC r46E r46Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
