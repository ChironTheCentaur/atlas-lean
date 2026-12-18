/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r05Mat

/-! Class A row `low_t-0.36-0.4096_a-0.06-0.065.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r05offS_eq : r05offS = KPack.offs 94 367 := by decide +kernel

theorem r05cv_eq : r05cv = FastEng.cvTab 94 := by decide +kernel

theorem r05tile0 :
    FastEng.tileOK 94 r05offS 0 3 r05cv r05PZ r05SC r05E r05Ml = true := by
  decide +kernel

theorem r05tile1 :
    FastEng.tileOK 94 r05offS 3 6 r05cv r05PZ r05SC r05E r05Ml = true := by
  decide +kernel

theorem r05tile2 :
    FastEng.tileOK 94 r05offS 6 9 r05cv r05PZ r05SC r05E r05Ml = true := by
  decide +kernel

theorem r05tile3 :
    FastEng.tileOK 94 r05offS 9 12 r05cv r05PZ r05SC r05E r05Ml = true := by
  decide +kernel

theorem r05tile4 :
    FastEng.tileOK 94 r05offS 12 16 r05cv r05PZ r05SC r05E r05Ml = true := by
  decide +kernel

theorem r05tile5 :
    FastEng.tileOK 94 r05offS 16 24 r05cv r05PZ r05SC r05E r05Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
