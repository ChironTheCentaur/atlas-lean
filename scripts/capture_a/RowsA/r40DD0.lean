/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r40Mat

/-! Class A row `low_t-0.4624-0.49_a-0.075-0.08.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r40glob : r40dd.globOK = true := by decide +kernel

theorem r40col0 : FastEng.blockOK r40dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r40col1 : FastEng.blockOK r40dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r40col2 : FastEng.blockOK r40dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r40col3 : FastEng.blockOK r40dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r40row0 : FastEng.blockOK r40dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r40row1 : FastEng.blockOK r40dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r40row2 : FastEng.blockOK r40dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r40row3 : FastEng.blockOK r40dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r40row4 : FastEng.blockOK r40dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r40row5 : FastEng.blockOK r40dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
