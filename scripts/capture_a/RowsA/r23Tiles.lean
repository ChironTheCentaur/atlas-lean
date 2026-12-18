/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.08-0.09.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r23offS_eq : r23offS = KPack.offs 95 367 := by decide +kernel

theorem r23cv_eq : r23cv = FastEng.cvTab 95 := by decide +kernel

theorem r23tile0 :
    FastEng.tileOK 95 r23offS 0 3 r23cv r23PZ r23SC r23E r23Ml = true := by
  decide +kernel

theorem r23tile1 :
    FastEng.tileOK 95 r23offS 3 6 r23cv r23PZ r23SC r23E r23Ml = true := by
  decide +kernel

theorem r23tile2 :
    FastEng.tileOK 95 r23offS 6 9 r23cv r23PZ r23SC r23E r23Ml = true := by
  decide +kernel

theorem r23tile3 :
    FastEng.tileOK 95 r23offS 9 12 r23cv r23PZ r23SC r23E r23Ml = true := by
  decide +kernel

theorem r23tile4 :
    FastEng.tileOK 95 r23offS 12 16 r23cv r23PZ r23SC r23E r23Ml = true := by
  decide +kernel

theorem r23tile5 :
    FastEng.tileOK 95 r23offS 16 24 r23cv r23PZ r23SC r23E r23Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
