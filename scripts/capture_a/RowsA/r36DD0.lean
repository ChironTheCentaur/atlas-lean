/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r36Mat

/-! Class A row `low_t-0.4624-0.49_a-0.05-0.06.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r36glob : r36dd.globOK = true := by decide +kernel

theorem r36col0 : FastEng.blockOK r36dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r36col1 : FastEng.blockOK r36dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r36col2 : FastEng.blockOK r36dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r36col3 : FastEng.blockOK r36dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r36row0 : FastEng.blockOK r36dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r36row1 : FastEng.blockOK r36dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r36row2 : FastEng.blockOK r36dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r36row3 : FastEng.blockOK r36dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r36row4 : FastEng.blockOK r36dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r36row5 : FastEng.blockOK r36dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
