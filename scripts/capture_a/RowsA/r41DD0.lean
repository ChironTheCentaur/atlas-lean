/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r41Mat

/-! Class A row `low_t-0.4624-0.49_a-0.08-0.085.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r41glob : r41dd.globOK = true := by decide +kernel

theorem r41col0 : FastEng.blockOK r41dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r41col1 : FastEng.blockOK r41dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r41col2 : FastEng.blockOK r41dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r41col3 : FastEng.blockOK r41dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r41row0 : FastEng.blockOK r41dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r41row1 : FastEng.blockOK r41dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r41row2 : FastEng.blockOK r41dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r41row3 : FastEng.blockOK r41dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r41row4 : FastEng.blockOK r41dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r41row5 : FastEng.blockOK r41dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
