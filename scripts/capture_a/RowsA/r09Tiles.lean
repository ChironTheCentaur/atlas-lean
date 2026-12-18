/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r09Mat

/-! Class A row `low_t-0.36-0.4096_a-0.09-0.1.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r09offS_eq : r09offS = KPack.offs 92 367 := by decide +kernel

theorem r09cv_eq : r09cv = FastEng.cvTab 92 := by decide +kernel

theorem r09tile0 :
    FastEng.tileOK 92 r09offS 0 3 r09cv r09PZ r09SC r09E r09Ml = true := by
  decide +kernel

theorem r09tile1 :
    FastEng.tileOK 92 r09offS 3 6 r09cv r09PZ r09SC r09E r09Ml = true := by
  decide +kernel

theorem r09tile2 :
    FastEng.tileOK 92 r09offS 6 9 r09cv r09PZ r09SC r09E r09Ml = true := by
  decide +kernel

theorem r09tile3 :
    FastEng.tileOK 92 r09offS 9 12 r09cv r09PZ r09SC r09E r09Ml = true := by
  decide +kernel

theorem r09tile4 :
    FastEng.tileOK 92 r09offS 12 16 r09cv r09PZ r09SC r09E r09Ml = true := by
  decide +kernel

theorem r09tile5 :
    FastEng.tileOK 92 r09offS 16 24 r09cv r09PZ r09SC r09E r09Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
