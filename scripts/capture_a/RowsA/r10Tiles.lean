/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10Mat

/-! Class A row `low_t-0.36-0.4096_a-0.1-0.12.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r10offS_eq : r10offS = KPack.offs 91 367 := by decide +kernel

theorem r10cv_eq : r10cv = FastEng.cvTab 91 := by decide +kernel

theorem r10tile0 :
    FastEng.tileOK 91 r10offS 0 3 r10cv r10PZ r10SC r10E r10Ml = true := by
  decide +kernel

theorem r10tile1 :
    FastEng.tileOK 91 r10offS 3 6 r10cv r10PZ r10SC r10E r10Ml = true := by
  decide +kernel

theorem r10tile2 :
    FastEng.tileOK 91 r10offS 6 9 r10cv r10PZ r10SC r10E r10Ml = true := by
  decide +kernel

theorem r10tile3 :
    FastEng.tileOK 91 r10offS 9 12 r10cv r10PZ r10SC r10E r10Ml = true := by
  decide +kernel

theorem r10tile4 :
    FastEng.tileOK 91 r10offS 12 16 r10cv r10PZ r10SC r10E r10Ml = true := by
  decide +kernel

theorem r10tile5 :
    FastEng.tileOK 91 r10offS 16 24 r10cv r10PZ r10SC r10E r10Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
