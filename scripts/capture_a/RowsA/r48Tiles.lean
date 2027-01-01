/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r48Mat

/-! Class A row `low_t-0.4624-0.49_a-0.3-0.49.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r48offS_eq : r48offS = KPack.offs 88 367 := by decide +kernel

theorem r48cv_eq : r48cv = FastEng.cvTab 88 := by decide +kernel

theorem r48tile0 :
    FastEng.tileOK 88 r48offS 0 3 r48cv r48PZ r48SC r48E r48Ml = true := by
  decide +kernel

theorem r48tile1 :
    FastEng.tileOK 88 r48offS 3 6 r48cv r48PZ r48SC r48E r48Ml = true := by
  decide +kernel

theorem r48tile2 :
    FastEng.tileOK 88 r48offS 6 9 r48cv r48PZ r48SC r48E r48Ml = true := by
  decide +kernel

theorem r48tile3 :
    FastEng.tileOK 88 r48offS 9 12 r48cv r48PZ r48SC r48E r48Ml = true := by
  decide +kernel

theorem r48tile4 :
    FastEng.tileOK 88 r48offS 12 16 r48cv r48PZ r48SC r48E r48Ml = true := by
  decide +kernel

theorem r48tile5 :
    FastEng.tileOK 88 r48offS 16 24 r48cv r48PZ r48SC r48E r48Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
