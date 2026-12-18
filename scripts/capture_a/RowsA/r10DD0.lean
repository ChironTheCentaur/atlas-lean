/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r10Mat

/-! Class A row `low_t-0.36-0.4096_a-0.1-0.12.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r10glob : r10dd.globOK = true := by decide +kernel

theorem r10col0 : FastEng.blockOK r10dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r10col1 : FastEng.blockOK r10dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r10col2 : FastEng.blockOK r10dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r10col3 : FastEng.blockOK r10dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r10row0 : FastEng.blockOK r10dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r10row1 : FastEng.blockOK r10dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r10row2 : FastEng.blockOK r10dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r10row3 : FastEng.blockOK r10dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r10row4 : FastEng.blockOK r10dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r10row5 : FastEng.blockOK r10dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
