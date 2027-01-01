/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r50Mat

/-! Class A row `low_ladder_rho-0.45.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r50glob : r50dd.globOK = true := by decide +kernel

theorem r50col0 : FastEng.blockOK r50dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r50col1 : FastEng.blockOK r50dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r50col2 : FastEng.blockOK r50dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r50col3 : FastEng.blockOK r50dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r50row0 : FastEng.blockOK r50dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r50row1 : FastEng.blockOK r50dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r50row2 : FastEng.blockOK r50dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r50row3 : FastEng.blockOK r50dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r50row4 : FastEng.blockOK r50dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r50row5 : FastEng.blockOK r50dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
