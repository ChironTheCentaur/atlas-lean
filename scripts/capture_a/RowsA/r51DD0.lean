/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r51Mat

/-! Class A row `low_ladder_rho-0.3.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r51glob : r51dd.globOK = true := by decide +kernel

theorem r51col0 : FastEng.blockOK r51dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r51col1 : FastEng.blockOK r51dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r51col2 : FastEng.blockOK r51dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r51col3 : FastEng.blockOK r51dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r51row0 : FastEng.blockOK r51dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r51row1 : FastEng.blockOK r51dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r51row2 : FastEng.blockOK r51dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r51row3 : FastEng.blockOK r51dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r51row4 : FastEng.blockOK r51dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r51row5 : FastEng.blockOK r51dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
