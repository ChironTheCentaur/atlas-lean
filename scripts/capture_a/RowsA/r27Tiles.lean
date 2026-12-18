/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r27Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.16-0.2.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r27offS_eq : r27offS = KPack.offs 91 367 := by decide +kernel

theorem r27cv_eq : r27cv = FastEng.cvTab 91 := by decide +kernel

theorem r27tile0 :
    FastEng.tileOK 91 r27offS 0 3 r27cv r27PZ r27SC r27E r27Ml = true := by
  decide +kernel

theorem r27tile1 :
    FastEng.tileOK 91 r27offS 3 6 r27cv r27PZ r27SC r27E r27Ml = true := by
  decide +kernel

theorem r27tile2 :
    FastEng.tileOK 91 r27offS 6 9 r27cv r27PZ r27SC r27E r27Ml = true := by
  decide +kernel

theorem r27tile3 :
    FastEng.tileOK 91 r27offS 9 12 r27cv r27PZ r27SC r27E r27Ml = true := by
  decide +kernel

theorem r27tile4 :
    FastEng.tileOK 91 r27offS 12 16 r27cv r27PZ r27SC r27E r27Ml = true := by
  decide +kernel

theorem r27tile5 :
    FastEng.tileOK 91 r27offS 16 24 r27cv r27PZ r27SC r27E r27Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
