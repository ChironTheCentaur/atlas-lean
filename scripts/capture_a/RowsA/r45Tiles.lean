/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r45Mat

/-! Class A row `low_t-0.4624-0.49_a-0.12-0.16.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r45offS_eq : r45offS = KPack.offs 92 367 := by decide +kernel

theorem r45cv_eq : r45cv = FastEng.cvTab 92 := by decide +kernel

theorem r45tile0 :
    FastEng.tileOK 92 r45offS 0 3 r45cv r45PZ r45SC r45E r45Ml = true := by
  decide +kernel

theorem r45tile1 :
    FastEng.tileOK 92 r45offS 3 6 r45cv r45PZ r45SC r45E r45Ml = true := by
  decide +kernel

theorem r45tile2 :
    FastEng.tileOK 92 r45offS 6 9 r45cv r45PZ r45SC r45E r45Ml = true := by
  decide +kernel

theorem r45tile3 :
    FastEng.tileOK 92 r45offS 9 12 r45cv r45PZ r45SC r45E r45Ml = true := by
  decide +kernel

theorem r45tile4 :
    FastEng.tileOK 92 r45offS 12 16 r45cv r45PZ r45SC r45E r45Ml = true := by
  decide +kernel

theorem r45tile5 :
    FastEng.tileOK 92 r45offS 16 24 r45cv r45PZ r45SC r45E r45Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
