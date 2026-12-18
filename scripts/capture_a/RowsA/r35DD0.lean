/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r35Mat

/-! Class A row `low_t-0.4624-0.49_a-0.04-0.05.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r35glob : r35dd.globOK = true := by decide +kernel

theorem r35col0 : FastEng.blockOK r35dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r35col1 : FastEng.blockOK r35dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r35col2 : FastEng.blockOK r35dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r35col3 : FastEng.blockOK r35dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r35row0 : FastEng.blockOK r35dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r35row1 : FastEng.blockOK r35dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r35row2 : FastEng.blockOK r35dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r35row3 : FastEng.blockOK r35dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r35row4 : FastEng.blockOK r35dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r35row5 : FastEng.blockOK r35dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
