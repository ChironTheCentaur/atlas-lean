/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36Mat

/-! Class A row `low_t-0.4624-0.49_a-0.05-0.06.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r36offS_eq : r36offS = KPack.offs 93 367 := by decide +kernel

theorem r36cv_eq : r36cv = FastEng.cvTab 93 := by decide +kernel

theorem r36tile0 :
    FastEng.tileOK 93 r36offS 0 3 r36cv r36PZ r36SC r36E r36Ml = true := by
  decide +kernel

theorem r36tile1 :
    FastEng.tileOK 93 r36offS 3 6 r36cv r36PZ r36SC r36E r36Ml = true := by
  decide +kernel

theorem r36tile2 :
    FastEng.tileOK 93 r36offS 6 9 r36cv r36PZ r36SC r36E r36Ml = true := by
  decide +kernel

theorem r36tile3 :
    FastEng.tileOK 93 r36offS 9 12 r36cv r36PZ r36SC r36E r36Ml = true := by
  decide +kernel

theorem r36tile4 :
    FastEng.tileOK 93 r36offS 12 16 r36cv r36PZ r36SC r36E r36Ml = true := by
  decide +kernel

theorem r36tile5 :
    FastEng.tileOK 93 r36offS 16 24 r36cv r36PZ r36SC r36E r36Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
