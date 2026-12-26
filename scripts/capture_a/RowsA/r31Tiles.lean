/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r31Mat

/-! Class A row `low_t-0.4356-0.4489_a-0.0775-0.08.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r31offS_eq : r31offS = KPack.offs 97 367 := by decide +kernel

theorem r31cv_eq : r31cv = FastEng.cvTab 97 := by decide +kernel

theorem r31tile0 :
    FastEng.tileOK 97 r31offS 0 3 r31cv r31PZ r31SC r31E r31Ml = true := by
  decide +kernel

theorem r31tile1 :
    FastEng.tileOK 97 r31offS 3 6 r31cv r31PZ r31SC r31E r31Ml = true := by
  decide +kernel

theorem r31tile2 :
    FastEng.tileOK 97 r31offS 6 9 r31cv r31PZ r31SC r31E r31Ml = true := by
  decide +kernel

theorem r31tile3 :
    FastEng.tileOK 97 r31offS 9 12 r31cv r31PZ r31SC r31E r31Ml = true := by
  decide +kernel

theorem r31tile4 :
    FastEng.tileOK 97 r31offS 12 16 r31cv r31PZ r31SC r31E r31Ml = true := by
  decide +kernel

theorem r31tile5 :
    FastEng.tileOK 97 r31offS 16 24 r31cv r31PZ r31SC r31E r31Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
