/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r13Mat

/-! Class A row `low_t-0.36-0.4096_a-0.2-0.3.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r13offS_eq : r13offS = KPack.offs 89 367 := by decide +kernel

theorem r13cv_eq : r13cv = FastEng.cvTab 89 := by decide +kernel

theorem r13tile0 :
    FastEng.tileOK 89 r13offS 0 3 r13cv r13PZ r13SC r13E r13Ml = true := by
  decide +kernel

theorem r13tile1 :
    FastEng.tileOK 89 r13offS 3 6 r13cv r13PZ r13SC r13E r13Ml = true := by
  decide +kernel

theorem r13tile2 :
    FastEng.tileOK 89 r13offS 6 9 r13cv r13PZ r13SC r13E r13Ml = true := by
  decide +kernel

theorem r13tile3 :
    FastEng.tileOK 89 r13offS 9 12 r13cv r13PZ r13SC r13E r13Ml = true := by
  decide +kernel

theorem r13tile4 :
    FastEng.tileOK 89 r13offS 12 16 r13cv r13PZ r13SC r13E r13Ml = true := by
  decide +kernel

theorem r13tile5 :
    FastEng.tileOK 89 r13offS 16 24 r13cv r13PZ r13SC r13E r13Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
