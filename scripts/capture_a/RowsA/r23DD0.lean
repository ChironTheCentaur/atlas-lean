/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r23Mat

/-! Class A row `low_t-0.4096-0.4624_a-0.08-0.09.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r23glob : r23dd.globOK = true := by decide +kernel

theorem r23col0 : FastEng.blockOK r23dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r23col1 : FastEng.blockOK r23dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r23col2 : FastEng.blockOK r23dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r23col3 : FastEng.blockOK r23dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r23row0 : FastEng.blockOK r23dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r23row1 : FastEng.blockOK r23dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r23row2 : FastEng.blockOK r23dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r23row3 : FastEng.blockOK r23dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r23row4 : FastEng.blockOK r23dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r23row5 : FastEng.blockOK r23dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
