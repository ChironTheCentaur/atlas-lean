/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r43Mat

/-! Class A row `low_t-0.4624-0.49_a-0.09-0.1.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r43offS_eq : r43offS = KPack.offs 91 367 := by decide +kernel

theorem r43cv_eq : r43cv = FastEng.cvTab 91 := by decide +kernel

theorem r43tile0 :
    FastEng.tileOK 91 r43offS 0 3 r43cv r43PZ r43SC r43E r43Ml = true := by
  decide +kernel

theorem r43tile1 :
    FastEng.tileOK 91 r43offS 3 6 r43cv r43PZ r43SC r43E r43Ml = true := by
  decide +kernel

theorem r43tile2 :
    FastEng.tileOK 91 r43offS 6 9 r43cv r43PZ r43SC r43E r43Ml = true := by
  decide +kernel

theorem r43tile3 :
    FastEng.tileOK 91 r43offS 9 12 r43cv r43PZ r43SC r43E r43Ml = true := by
  decide +kernel

theorem r43tile4 :
    FastEng.tileOK 91 r43offS 12 16 r43cv r43PZ r43SC r43E r43Ml = true := by
  decide +kernel

theorem r43tile5 :
    FastEng.tileOK 91 r43offS 16 24 r43cv r43PZ r43SC r43E r43Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
