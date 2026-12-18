/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.RowsA.r06Mat

/-! Class A row `low_t-0.36-0.4096_a-0.065-0.07.json`: dominance blocks, part 0. -/

public section

namespace SpherePackingDimensionFour.Capture.RowsA

theorem r06glob : r06dd.globOK = true := by decide +kernel

theorem r06col0 : FastEng.blockOK r06dd.colOK 367 (92 * 0) 92 = true := by
  decide +kernel

theorem r06col1 : FastEng.blockOK r06dd.colOK 367 (92 * 1) 92 = true := by
  decide +kernel

theorem r06col2 : FastEng.blockOK r06dd.colOK 367 (92 * 2) 92 = true := by
  decide +kernel

theorem r06col3 : FastEng.blockOK r06dd.colOK 367 (92 * 3) 92 = true := by
  decide +kernel

theorem r06row0 : FastEng.blockOK r06dd.rowOK 367 (23 * 0) 23 = true := by
  decide +kernel

theorem r06row1 : FastEng.blockOK r06dd.rowOK 367 (23 * 1) 23 = true := by
  decide +kernel

theorem r06row2 : FastEng.blockOK r06dd.rowOK 367 (23 * 2) 23 = true := by
  decide +kernel

theorem r06row3 : FastEng.blockOK r06dd.rowOK 367 (23 * 3) 23 = true := by
  decide +kernel

theorem r06row4 : FastEng.blockOK r06dd.rowOK 367 (23 * 4) 23 = true := by
  decide +kernel

theorem r06row5 : FastEng.blockOK r06dd.rowOK 367 (23 * 5) 23 = true := by
  decide +kernel

end SpherePackingDimensionFour.Capture.RowsA
