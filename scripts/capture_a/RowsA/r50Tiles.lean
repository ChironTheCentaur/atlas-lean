/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50Mat

/-! Class A row `low_ladder_rho-0.45.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r50offS_eq : r50offS = KPack.offs 86 367 := by decide +kernel

theorem r50cv_eq : r50cv = FastEng.cvTab 86 := by decide +kernel

theorem r50tile0 :
    FastEng.tileOK 86 r50offS 0 3 r50cv r50PZ r50SC r50E r50Ml = true := by
  decide +kernel

theorem r50tile1 :
    FastEng.tileOK 86 r50offS 3 6 r50cv r50PZ r50SC r50E r50Ml = true := by
  decide +kernel

theorem r50tile2 :
    FastEng.tileOK 86 r50offS 6 9 r50cv r50PZ r50SC r50E r50Ml = true := by
  decide +kernel

theorem r50tile3 :
    FastEng.tileOK 86 r50offS 9 12 r50cv r50PZ r50SC r50E r50Ml = true := by
  decide +kernel

theorem r50tile4 :
    FastEng.tileOK 86 r50offS 12 16 r50cv r50PZ r50SC r50E r50Ml = true := by
  decide +kernel

theorem r50tile5 :
    FastEng.tileOK 86 r50offS 16 24 r50cv r50PZ r50SC r50E r50Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
