/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r47Mat

/-! Class A row `low_t-0.4624-0.49_a-0.2-0.3.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r47offS_eq : r47offS = KPack.offs 91 367 := by decide +kernel

theorem r47cv_eq : r47cv = FastEng.cvTab 91 := by decide +kernel

theorem r47tile0 :
    FastEng.tileOK 91 r47offS 0 3 r47cv r47PZ r47SC r47E r47Ml = true := by
  decide +kernel

theorem r47tile1 :
    FastEng.tileOK 91 r47offS 3 6 r47cv r47PZ r47SC r47E r47Ml = true := by
  decide +kernel

theorem r47tile2 :
    FastEng.tileOK 91 r47offS 6 9 r47cv r47PZ r47SC r47E r47Ml = true := by
  decide +kernel

theorem r47tile3 :
    FastEng.tileOK 91 r47offS 9 12 r47cv r47PZ r47SC r47E r47Ml = true := by
  decide +kernel

theorem r47tile4 :
    FastEng.tileOK 91 r47offS 12 16 r47cv r47PZ r47SC r47E r47Ml = true := by
  decide +kernel

theorem r47tile5 :
    FastEng.tileOK 91 r47offS 16 24 r47cv r47PZ r47SC r47E r47Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
