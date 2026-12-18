/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r07Mat

/-! Class A row `low_t-0.36-0.4096_a-0.075-0.08.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r07glob : r07dd.globOK = true := by decide +kernel

theorem r07col0 : FastEng.blockOK r07dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r07col1 : FastEng.blockOK r07dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r07col2 : FastEng.blockOK r07dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r07col3 : FastEng.blockOK r07dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r07row0 : FastEng.blockOK r07dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r07row1 : FastEng.blockOK r07dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r07row2 : FastEng.blockOK r07dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r07row3 : FastEng.blockOK r07dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r07row4 : FastEng.blockOK r07dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r07row5 : FastEng.blockOK r07dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
