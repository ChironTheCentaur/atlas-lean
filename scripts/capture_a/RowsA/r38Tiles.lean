/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r38Mat

/-! Class A row `low_t-0.4624-0.49_a-0.065-0.07.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r38offS_eq : r38offS = KPack.offs 91 367 := by decide +kernel

theorem r38cv_eq : r38cv = FastEng.cvTab 91 := by decide +kernel

theorem r38tile0 :
    FastEng.tileOK 91 r38offS 0 3 r38cv r38PZ r38SC r38E r38Ml = true := by
  decide +kernel

theorem r38tile1 :
    FastEng.tileOK 91 r38offS 3 6 r38cv r38PZ r38SC r38E r38Ml = true := by
  decide +kernel

theorem r38tile2 :
    FastEng.tileOK 91 r38offS 6 9 r38cv r38PZ r38SC r38E r38Ml = true := by
  decide +kernel

theorem r38tile3 :
    FastEng.tileOK 91 r38offS 9 12 r38cv r38PZ r38SC r38E r38Ml = true := by
  decide +kernel

theorem r38tile4 :
    FastEng.tileOK 91 r38offS 12 16 r38cv r38PZ r38SC r38E r38Ml = true := by
  decide +kernel

theorem r38tile5 :
    FastEng.tileOK 91 r38offS 16 24 r38cv r38PZ r38SC r38E r38Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
