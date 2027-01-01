/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r42Mat

/-! Class A row `low_t-0.4624-0.49_a-0.085-0.09.json`: the column tiles of the engine agree with the stored matrix. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

set_option maxRecDepth 200000

theorem r42offS_eq : r42offS = KPack.offs 90 367 := by decide +kernel

theorem r42cv_eq : r42cv = FastEng.cvTab 90 := by decide +kernel

theorem r42tile0 :
    FastEng.tileOK 90 r42offS 0 3 r42cv r42PZ r42SC r42E r42Ml = true := by
  decide +kernel

theorem r42tile1 :
    FastEng.tileOK 90 r42offS 3 6 r42cv r42PZ r42SC r42E r42Ml = true := by
  decide +kernel

theorem r42tile2 :
    FastEng.tileOK 90 r42offS 6 9 r42cv r42PZ r42SC r42E r42Ml = true := by
  decide +kernel

theorem r42tile3 :
    FastEng.tileOK 90 r42offS 9 12 r42cv r42PZ r42SC r42E r42Ml = true := by
  decide +kernel

theorem r42tile4 :
    FastEng.tileOK 90 r42offS 12 16 r42cv r42PZ r42SC r42E r42Ml = true := by
  decide +kernel

theorem r42tile5 :
    FastEng.tileOK 90 r42offS 16 24 r42cv r42PZ r42SC r42E r42Ml = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
