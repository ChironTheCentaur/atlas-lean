/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06Mat

/-! Class A row `low_t-0.36-0.4096_a-0.065-0.07.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r06offS_eq : r06offS = KPack.offs 94 367 := by decide +kernel

theorem r06cv_eq : r06cv = FastEng.cvTab 94 := by decide +kernel

theorem r06tile0 :
    FastEng.tileOK 94 r06offS 0 3 r06cv r06PZ r06SC r06E r06Ml = true := by
  decide +kernel

theorem r06tile1 :
    FastEng.tileOK 94 r06offS 3 6 r06cv r06PZ r06SC r06E r06Ml = true := by
  decide +kernel

theorem r06tile2 :
    FastEng.tileOK 94 r06offS 6 9 r06cv r06PZ r06SC r06E r06Ml = true := by
  decide +kernel

theorem r06tile3 :
    FastEng.tileOK 94 r06offS 9 12 r06cv r06PZ r06SC r06E r06Ml = true := by
  decide +kernel

theorem r06tile4 :
    FastEng.tileOK 94 r06offS 12 16 r06cv r06PZ r06SC r06E r06Ml = true := by
  decide +kernel

theorem r06tile5 :
    FastEng.tileOK 94 r06offS 16 24 r06cv r06PZ r06SC r06E r06Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
