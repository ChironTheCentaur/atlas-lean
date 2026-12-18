/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r22Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.07-0.075.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r22offS_eq : r22offS = KPack.offs 95 367 := by decide +kernel

theorem r22cv_eq : r22cv = FastEng.cvTab 95 := by decide +kernel

theorem r22tile0 :
    FastEng.tileOK 95 r22offS 0 3 r22cv r22PZ r22SC r22E r22Ml = true := by
  decide +kernel

theorem r22tile1 :
    FastEng.tileOK 95 r22offS 3 6 r22cv r22PZ r22SC r22E r22Ml = true := by
  decide +kernel

theorem r22tile2 :
    FastEng.tileOK 95 r22offS 6 9 r22cv r22PZ r22SC r22E r22Ml = true := by
  decide +kernel

theorem r22tile3 :
    FastEng.tileOK 95 r22offS 9 12 r22cv r22PZ r22SC r22E r22Ml = true := by
  decide +kernel

theorem r22tile4 :
    FastEng.tileOK 95 r22offS 12 16 r22cv r22PZ r22SC r22E r22Ml = true := by
  decide +kernel

theorem r22tile5 :
    FastEng.tileOK 95 r22offS 16 24 r22cv r22PZ r22SC r22E r22Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
